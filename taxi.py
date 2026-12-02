import asyncio
import csv
import html
import io
import json
import logging
import math
import os
import re
import shutil
import sqlite3
import tempfile
import time
import unicodedata
from collections import Counter
from datetime import datetime, timezone, timedelta

import aiohttp
from telethon import TelegramClient, events
from telethon.errors import FloodWaitError, PeerFloodError, UserIsBlockedError
from telethon.tl.types import User

try:
    from sklearn.feature_extraction.text import TfidfVectorizer
    from sklearn.linear_model import LogisticRegression
    from sklearn.pipeline import make_pipeline
    SKLEARN_AVAILABLE = True
except ImportError:
    SKLEARN_AVAILABLE = False

try:
    import speech_recognition as sr
except ImportError:
    sr = None

# ================= SOZLAMALAR =================
API_ID = 35482939
API_HASH = "59334df9a77a55e76930f84fea012bdd"
SESSION_NAME = "taxi_hunter"

BOT_TOKEN = "8943887573:AAHnQ7iDjOAAdr6YW0NSJEjV6FrDhhZUXy8"
TARGET_CHANNEL = -1004312237206  # Bot shu kanalda ADMIN (Post + Edit + Delete ruxsati bilan)
OWNER_ID = 502193746             # Faqat sizning Telegram ID ingiz

MAX_VOICE_SECONDS = 30
MAX_POSTS_PER_USER_2H = 3  # Guruhlardagi dispetcher / spam himoyasi
DB_FILE = "taxi_pro.db"
LEARNED_FILE = "learned_data.json"
UZB_TZ = timezone(timedelta(hours=5))
# ==============================================

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger("TaxiPro")

client = TelegramClient(SESSION_NAME, API_ID, API_HASH)
http_session: aiohttp.ClientSession | None = None
voice_semaphore = asyncio.Semaphore(3)
recognizer = sr.Recognizer() if sr else None
FFMPEG_AVAILABLE = shutil.which("ffmpeg") is not None

CATEGORY_META = {
    "taxi": ("🚕", "Taksi"),
    "pochta": ("📦", "Pochta"),
    "mashina": ("🚗", "Mashina"),
}

DEFAULT_SETTINGS = {
    "active": "1",
    "listen_channels": "1",
    "voice": "1",
    "cat_taxi": "1",
    "cat_pochta": "1",
    "cat_mashina": "1",
    "region_filter": "ALL",
    "dm_template": "Assalomu alaykum! Qayerdan qayerga ketasiz? Hozir bo'sh mashina bor.",
    "group_reply_template": "Assalomu alaykum! Bo'sh mashina bor, lichkangizga yozib qo'ydim.",
}

# Tezkor RAM keshlari
blacklist_cache: set[int] = set()
muted_chats_cache: set[int] = set()
recent_msg_cache: dict[str, float] = {}
user_post_times: dict[str, list[float]] = {}
chat_cache: dict[int, tuple[str, str | None]] = {}
settings_cache: dict[str, str] = dict(DEFAULT_SETTINGS)


# ================= 1. SQLITE BAZA VA AVTO-MIGRATSIYA =================
class Database:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        self._init_tables()
        self._load_caches()

    def _init_tables(self):
        with self.conn:
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS orders (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    channel_msg_id INTEGER,
                    source_chat_id INTEGER,
                    source_msg_id INTEGER,
                    source_type TEXT DEFAULT 'group',
                    client_id INTEGER,
                    client_name TEXT,
                    client_username TEXT,
                    phone TEXT,
                    group_title TEXT,
                    msg_link TEXT,
                    original_text TEXT,
                    post_html TEXT,
                    route TEXT,
                    category TEXT DEFAULT 'taxi',
                    is_voice INTEGER DEFAULT 0,
                    confidence INTEGER DEFAULT 90,
                    status TEXT DEFAULT 'open',
                    taken_at TEXT,
                    created_at REAL
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS blacklist (
                    user_id INTEGER PRIMARY KEY,
                    reason TEXT,
                    added_at REAL
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS muted_groups (
                    chat_id INTEGER PRIMARY KEY,
                    title TEXT,
                    added_at REAL
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS reject_strikes (
                    user_id INTEGER PRIMARY KEY,
                    strikes INTEGER DEFAULT 1
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS settings (
                    key TEXT PRIMARY KEY,
                    value TEXT
                )
            """)
            cols = {r["name"] for r in self.conn.execute("PRAGMA table_info(orders)").fetchall()}
            migrations = {
                "category": "TEXT DEFAULT 'taxi'",
                "is_voice": "INTEGER DEFAULT 0",
                "source_chat_id": "INTEGER",
                "source_msg_id": "INTEGER",
                "source_type": "TEXT DEFAULT 'group'",
                "confidence": "INTEGER DEFAULT 90",
            }
            for col, col_def in migrations.items():
                if col not in cols:
                    self.conn.execute(f"ALTER TABLE orders ADD COLUMN {col} {col_def}")

    def _load_caches(self):
        for r in self.conn.execute("SELECT user_id FROM blacklist").fetchall():
            blacklist_cache.add(r["user_id"])
        for r in self.conn.execute("SELECT chat_id FROM muted_groups").fetchall():
            muted_chats_cache.add(r["chat_id"])
        for r in self.conn.execute("SELECT key, value FROM settings").fetchall():
            settings_cache[r["key"]] = r["value"]

    def set_setting(self, key: str, value: str):
        settings_cache[key] = value
        with self.conn:
            self.conn.execute("INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)", (key, value))

    def add_blacklist(self, user_id: int, reason: str = "Bloklandi"):
        if user_id <= 0:
            return
        blacklist_cache.add(user_id)
        with self.conn:
            self.conn.execute(
                "INSERT OR REPLACE INTO blacklist (user_id, reason, added_at) VALUES (?, ?, ?)",
                (user_id, reason, time.time()),
            )

    def remove_blacklist(self, user_id: int):
        blacklist_cache.discard(user_id)
        with self.conn:
            self.conn.execute("DELETE FROM blacklist WHERE user_id = ?", (user_id,))
            self.conn.execute("DELETE FROM reject_strikes WHERE user_id = ?", (user_id,))

    def mute_chat(self, chat_id: int, title: str = ""):
        muted_chats_cache.add(chat_id)
        with self.conn:
            self.conn.execute(
                "INSERT OR REPLACE INTO muted_groups (chat_id, title, added_at) VALUES (?, ?, ?)",
                (chat_id, title, time.time()),
            )

    def unmute_chat(self, chat_id: int):
        muted_chats_cache.discard(chat_id)
        with self.conn:
            self.conn.execute("DELETE FROM muted_groups WHERE chat_id = ?", (chat_id,))

    def record_reject_strike(self, user_id: int) -> int:
        if user_id <= 0:
            return 0
        row = self.conn.execute("SELECT strikes FROM reject_strikes WHERE user_id = ?", (user_id,)).fetchone()
        strikes = (row["strikes"] + 1) if row else 1
        with self.conn:
            self.conn.execute("INSERT OR REPLACE INTO reject_strikes (user_id, strikes) VALUES (?, ?)", (user_id, strikes))
        if strikes >= 2:
            self.add_blacklist(user_id, "2 marta haydovchi deb rad etildi")
        return strikes

    def create_order(self, data: dict) -> int:
        with self.conn:
            cur = self.conn.execute(
                """
                INSERT INTO orders (
                    source_chat_id, source_msg_id, source_type, client_id, client_name,
                    client_username, phone, group_title, msg_link,
                    original_text, route, category, is_voice, confidence, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    data["source_chat_id"], data["source_msg_id"], data["source_type"],
                    data["client_id"], data["client_name"], data["client_username"],
                    data["phone"], data["group_title"], data["msg_link"],
                    data["original_text"], data["route"], data["category"],
                    1 if data["is_voice"] else 0, data["confidence"], time.time(),
                ),
            )
            return cur.lastrowid

    def attach_channel_message(self, order_id: int, msg_id: int, post_html: str):
        with self.conn:
            self.conn.execute(
                "UPDATE orders SET channel_msg_id = ?, post_html = ? WHERE id = ?",
                (msg_id, post_html, order_id),
            )

    def get_order(self, order_id: int):
        return self.conn.execute("SELECT * FROM orders WHERE id = ?", (order_id,)).fetchone()

    def mark_taken(self, order_id: int, taken_at: str):
        with self.conn:
            cur = self.conn.execute(
                "UPDATE orders SET status = 'taken', taken_at = ? WHERE id = ? AND status = 'open'",
                (taken_at, order_id),
            )
            if cur.rowcount == 0:
                return None
        return self.get_order(order_id)

    def mark_rejected(self, order_id: int):
        with self.conn:
            self.conn.execute("UPDATE orders SET status = 'rejected' WHERE id = ?", (order_id,))
        return self.get_order(order_id)

    def get_period_analytics(self, start_ts: float = 0.0) -> dict:
        row = self.conn.execute(
            """
            SELECT
                COUNT(*) AS total,
                SUM(CASE WHEN status = 'taken' THEN 1 ELSE 0 END) AS taken,
                SUM(CASE WHEN status = 'open' THEN 1 ELSE 0 END) AS open_cnt,
                SUM(CASE WHEN category = 'taxi' THEN 1 ELSE 0 END) AS taxi_cnt,
                SUM(CASE WHEN category = 'pochta' THEN 1 ELSE 0 END) AS pochta_cnt,
                SUM(CASE WHEN category = 'mashina' THEN 1 ELSE 0 END) AS mashina_cnt,
                SUM(CASE WHEN is_voice = 1 THEN 1 ELSE 0 END) AS voice_cnt,
                SUM(CASE WHEN source_type = 'channel' THEN 1 ELSE 0 END) AS channel_cnt
            FROM orders
            WHERE created_at >= ? AND status != 'rejected'
            """,
            (start_ts,),
        ).fetchone()
        return {k: (row[k] or 0) for k in row.keys()}

    def get_rejected_count(self, start_ts: float = 0.0) -> int:
        return self.conn.execute(
            "SELECT COUNT(*) FROM orders WHERE created_at >= ? AND status = 'rejected'",
            (start_ts,),
        ).fetchone()[0]

    def get_last_7_days_trend(self) -> list[tuple[str, int]]:
        now = datetime.now(UZB_TZ)
        result = []
        for i in range(6, -1, -1):
            day = (now - timedelta(days=i)).replace(hour=0, minute=0, second=0, microsecond=0)
            cnt = self.conn.execute(
                "SELECT COUNT(*) FROM orders WHERE created_at >= ? AND created_at < ? AND status != 'rejected'",
                (day.timestamp(), (day + timedelta(days=1)).timestamp()),
            ).fetchone()[0]
            result.append((day.strftime("%d.%m"), cnt))
        return result

    def get_peak_hours(self, start_ts: float = 0.0) -> list[tuple[int, int]]:
        rows = self.conn.execute(
            "SELECT created_at FROM orders WHERE created_at >= ? AND status != 'rejected'",
            (start_ts,),
        ).fetchall()
        counts: dict[int, int] = {}
        for r in rows:
            h = datetime.fromtimestamp(r["created_at"], tz=UZB_TZ).hour
            counts[h] = counts.get(h, 0) + 1
        return sorted(counts.items(), key=lambda x: x[1], reverse=True)[:5]

    def get_top_sources_and_routes(self, start_ts: float = 0.0):
        sources = self.conn.execute(
            """
            SELECT group_title, source_chat_id, source_type, COUNT(*) AS cnt
            FROM orders WHERE created_at >= ? AND status != 'rejected'
            GROUP BY group_title ORDER BY cnt DESC LIMIT 8
            """,
            (start_ts,),
        ).fetchall()
        routes = self.conn.execute(
            """
            SELECT route, COUNT(*) AS cnt
            FROM orders WHERE created_at >= ? AND status != 'rejected' AND route != 'Aniqlanmadi'
            GROUP BY route ORDER BY cnt DESC LIMIT 8
            """,
            (start_ts,),
        ).fetchall()
        return sources, routes

    def export_csv_bytes(self) -> bytes:
        rows = self.conn.execute(
            """
            SELECT id, created_at, status, source_type, category, route, client_name,
                   client_id, client_username, phone, group_title, is_voice, original_text
            FROM orders WHERE status != 'rejected' ORDER BY id DESC LIMIT 2000
            """
        ).fetchall()
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow([
            "ID", "Sana/Vaqt", "Holat", "Manba turi", "Toifa", "Yo'nalish", "Mijoz",
            "User ID", "Username", "Telefon", "Manba nomi", "Ovozli", "Asl xabar",
        ])
        for r in rows:
            dt = datetime.fromtimestamp(r["created_at"], tz=UZB_TZ).strftime("%Y-%m-%d %H:%M")
            writer.writerow([
                r["id"], dt, r["status"],
                "Kanal" if r["source_type"] == "channel" else "Guruh",
                r["category"], r["route"], r["client_name"],
                r["client_id"] if r["client_id"] else "",
                r["client_username"] or "", r["phone"] or "",
                r["group_title"], "Ha" if r["is_voice"] else "Yo'q",
                r["original_text"].replace("\n", " "),
            ])
        return ("\ufeff" + buf.getvalue()).encode("utf-8")


db = Database(DB_FILE)


# ================= 2. 4 TILLI NORMALIZATSIYA (KRILL + LOTIN + RUS + EN) =================
CYR_TO_LAT = str.maketrans({
    "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "yo",
    "ж": "j", "з": "z", "и": "i", "й": "y", "к": "k", "л": "l", "м": "m",
    "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u",
    "ф": "f", "х": "x", "ц": "ts", "ч": "ch", "ш": "sh", "щ": "sh",
    "ъ": "", "ы": "i", "ь": "", "э": "e", "ю": "yu", "я": "ya",
    "ў": "o", "ӯ": "o", "қ": "q", "ғ": "g", "ҳ": "h",
    "і": "i", "ї": "i", "є": "e", "ә": "a", "ө": "o", "ү": "u", "ұ": "u", "ң": "n",
})

RE_APOSTROPHE = re.compile(r"['`’‘ʻʼ]")
RE_NON_ALNUM = re.compile(r"[^a-z0-9\s]")
RE_NON_ALNUM_TIME = re.compile(r"[^a-z0-9\s:]")
RE_SPACES = re.compile(r"\s+")
RE_REPEAT_CHARS = re.compile(r"(.)\1{2,}")


def normalize_text(text: str, keep_colon: bool = False) -> str:
    t = unicodedata.normalize("NFC", text).lower()
    t = t.translate(CYR_TO_LAT)
    t = RE_APOSTROPHE.sub("", t)
    t = RE_REPEAT_CHARS.sub(r"\1\1", t)
    t = (RE_NON_ALNUM_TIME if keep_colon else RE_NON_ALNUM).sub(" ", t)
    return RE_SPACES.sub(" ", t).strip()


REGIONS_RAW = {
    "Toshkent": r"\b(?:toshk\w*|tashk\w*|chilonzor|chilanzar|yunusobod|yunusabad|sergeli|qoyliq|kuylik|bektemir|uchtepa|olmazor|shayxontohur|mirzo ulugbek)",
    "Samarqand": r"\b(?:samarq\w*|samark\w*|urgut\w*|kattaqorg\w*|kattakurg\w*|bulungur\w*|oqdaryo|jombo[yi])",
    "Buxoro": r"\b(?:buxor\w*|buxar\w*|bukhar\w*|gijduvon|gijd\w*|kogon|kagan|vobkent|romitan|qorakol)",
    "Fargona": r"\b(?:fargon\w*|fergan\w*|qoqon\w*|kokand\w*|kukon\w*|margilon\w*|margilan\w*|quva\w*|rishton\w*|beshariq\w*|oltiariq)",
    "Andijon": r"\b(?:andij\w*|andizh\w*|andijan\w*|asaka\w*|shahrixon\w*|shaxrixon\w*|xonobod\w*|xanabad\w*|marhamat\w*|paxtaobod)",
    "Namangan": r"\b(?:namang\w*|chust\w*|pop\b|kosonsoy\w*|kasansay\w*|chortoq\w*|uchqorg\w*|turakurgon|mingbuloq)",
    "Vodiy": r"\b(?:vodiy\w*|vodi\b|dolina)",
    "Qashqadaryo": r"\b(?:qashqad\w*|kashkad\w*|qarshi\w*|karshi\w*|shahrisabz\w*|shaxrisabz\w*|kitob\w*|guzor\w*|koson\w*|muborak\w*|chiroqchi)",
    "Surxondaryo": r"\b(?:surxond\w*|surxand\w*|surkhand\w*|termiz\w*|termez\w*|denov\w*|denau\w*|sherobod\w*|jarqorg\w*|boysun\w*|qumqorgon)",
    "Jizzax": r"\b(?:jizzax\w*|jizax\w*|djiz\w*|jizzakh\w*|zomin\w*|zaamin\w*|gallaorol\w*|paxtakor\w*|dostlik)",
    "Sirdaryo": r"\b(?:sirdar\w*|syrdar\w*|guliston\w*|gulistan\w*|yangiyer\w*|shirin\w*|baxt\b|boyovut)",
    "Navoiy": r"\b(?:navoi\w*|zarafshon\w*|zarafshan\w*|uchquduq\w*|uchkuduk\w*|karmana\w*|qiziltepa)",
    "Xorazm": r"\b(?:xorazm\w*|xorezm\w*|khorezm\w*|urganch\w*|urgench\w*|xiva\b|khiva\b|hazorasp\w*|bogot\w*|xonqa)",
    "Nukus": r"\b(?:nukus\w*|qoraqalp\w*|karakalp\w*|beruniy\w*|tortkol\w*|turtkul\w*|xojayli|kungirot)",
    "Angren": r"\b(?:angren\w*|olmaliq\w*|almalik\w*|almalyk\w*|chirchiq\w*|chirchik\w*|ohangaron\w*|axangaran\w*|bekobod\w*|bekabad\w*|yangiyol\w*)",
}
REGIONS_COMPILED = {city: re.compile(pat) for city, pat in REGIONS_RAW.items()}

RE_POCHTA = re.compile(
    r"\b(?:pochta\w*|posilk\w*|posylk\w*|dostavk\w*|yuk\b|sumka\w*|hujjat\w*|xujjat\w*|"
    r"dokument\w*|paket\w*|karobka\w*|korobk\w*|dori\w*|berib yubor\w*|jonatish\w*|"
    r"peredat\b|otpravit\b|parcel\w*|package\w*|deliver\w*|cargo\b|luggage\b|box\b)"
)
RE_MASHINA = re.compile(
    r"\b(?:moshin\w*|moshna\w*|mashin\w*|avto\b|damas\w*|labo\b|gazel\w*|fura\b|"
    r"cobalt\w*|kobalt\w*|gentra\w*|jentra\w*|lacetti\w*|malibu\w*|nexia\w*|neksiya\w*|"
    r"spark\w*|monza\w*|tracker\w*|salon\b|zakaz\w*|car\b|van\b|minivan\b|sedan\b|vehicle\b)"
)
RE_TAXI = re.compile(r"\b(?:taks\w*|tax\w*|cab\b|ride\b|driver\b|voditel\w*)")

RE_PEOPLE = re.compile(
    r"\b([1-6]|bir|bitta|ikki|uch|tort|besh|odin|dva|tri|chetire|one|two|three|four)\s*"
    r"(?:ta\s*)?(?:kishi\w*|odam\w*|nafar\w*|yoluvchi\w*|yolovchi\w*|chelovek\w*|pasajir\w*|passajir\w*|joy\b|mesta?\b|people|person\w*|passenger\w*|seat\w*)"
)
WORD_NUM_MAP = {
    "bir": "1", "bitta": "1", "odin": "1", "one": "1",
    "ikki": "2", "dva": "2", "two": "2",
    "uch": "3", "tri": "3", "three": "3",
    "tort": "4", "chetire": "4", "four": "4",
    "besh": "5",
}
RE_URGENT = re.compile(
    r"\b(?:srochn\w*|hozir\w*|xozir\w*|tezda|tezroq|zudlik\w*|shoshilinch|bugun|"
    r"seychas|srazu|urgent\w*|asap|right now|now\b|immediately)\b"
)
RE_TIME = re.compile(
    r"\b(?:soat\s*\d{1,2}(?::\d{2})?|\d{1,2}:\d{2}|ertaga|ertalab|kechqurun|abetda|tushda|"
    r"segodnya|zavtra|utrom|vecherom|tomorrow|today|tonight|morning|evening)\b"
)
RE_PRICE = re.compile(r"\b(\d{2,3}\s*(?:ming|min|000|sum|som|usd|\$))\b")
RE_PHONE = re.compile(
    r"(?:\+?998[\s\-\.]?)?\(?(?:90|91|93|94|95|97|98|99|88|77|50|33|20|71)\)?[\s\-\.]?\d{3}[\s\-\.]?\d{2}[\s\-\.]?\d{2}"
    r"|\+\d{1,3}[\s\-\.]?\(?\d{2,3}\)?[\s\-\.]?\d{3}[\s\-\.]?\d{2,4}[\s\-\.]?\d{0,4}"
)
RE_MENTION = re.compile(r"(?:@|t\.me/)([a-zA-Z][a-zA-Z0-9_]{3,31})")

# ================= 3. KONTEKSTLI AQLLI MIJOZ / HAYDOVCHI QOIDALARI =================
RE_HARD_DRIVER = re.compile(
    r"\b(?:odam\s+olam\w*|yolovchi\s+olam\w*|pochta\s+olam\w*|yuk\s+olam\w*|posilk\w*\s+olam\w*|"
    r"passajir\w*\s+beru|beru\s+passajir\w*|vozmu\s+(?:lyud\w*|passajir\w*|chelovek\w*|posilk\w*|gruz\w*)|"
    r"taks[iy]\s+xizmat\w*|taks[iy]\s+hizmat\w*|tax[iy]\s+xizmat\w*|taks[iy]\s+uslug\w*|taxi\s+service|"
    r"har\s+kuni\s+qatnov|xar\s+kuni\s+qatnov|doimiy\s+qatnov|kruglosutochn\w*|"
    r"arzon\s+narxda\s+(?:yur|ket|olib)|komfort\s+moshin\w*|komfort\s+avto|"
    r"yuraman\b|yuramiz\b|chiqaman\b|chiqamiz\b|olib\s+ketaman\b|olib\s+ketamiz\b|"
    r"yetkazib\s+beraman\b|yetkazib\s+beramiz\b|dostavka\s+qilam\w*|available\s+for\s+ride|i\s+am\s+a\s+driver|"
    r"free\s+seats?\s+available|have\s+\d\s+(?:free\s+)?seats?)"
)

RE_SOFT_DRIVER = re.compile(
    r"\b(?:taks[iy]\s+bor\b(?!\s*mi|\s*ekanmi)|tax[iy]\s+bor\b(?!\s*mi|\s*ekanmi)|"
    r"mosh[iy]?n\w*\s+bor\b(?!\s*mi|\s*ekanmi)|mashin\w*\s+bor\b(?!\s*mi|\s*ekanmi)|"
    r"avto\s+bor\b(?!\s*mi)|damas\s+bor\b(?!\s*mi)|labo\s+bor\b(?!\s*mi)|"
    r"bosh\s+joy\w*\s+bor\b(?!\s*mi)|bosh\s+moshin\w*\s+bor\b(?!\s*mi)|"
    r"\d\s*(?:ta\s*)?(?:bosh\s+)?joy\s+bor\b(?!\s*mi)|"
    r"est\s+(?:svobodn\w*\s+mest\w*|taks[iy]|mashin\w*)(?!\s*li)|"
    r"svobodn\w*\s+mest\w*\s+est|"
    r"edu\s+v\s+\w+|poedu\s+v\s+\w+|vyyezj\w*\s+v\s+\w+|"
    r"cobalt\s+bor\b|kobalt\s+bor\b|gentra\s+bor\b|jentra\s+bor\b|lacetti\s+bor\b|malibu\s+bor\b)"
)

RE_STRONG_CLIENT = re.compile(
    r"(?:"
    r"\b(?:taks\w*|tax\w*|mosh\w*|mashin\w*|avto|damas|labo|gazel|cobalt|kobalt|gentra|jentra|salon|joy)\s+"
    r"(?:ker[ae]?k?|kerek|krk|kk|bormi\w*|bor\s*mi\w*|bor\s*ekanmi|topiladimi|izlayap\w*|qidiryap\w*|qidirayap\w*|zarur|lozim)\b"
    r"|\b(?:ker[ae]?k?|kerek|krk|kk)\s+(?:taks\w*|tax\w*|mosh\w*|mashin\w*|damas|labo|pochta)\b"
    r"|\b(?:taks\w*|tax\w*|mosh\w*|mashin\w*)\s+\w{2,20}\s+(?:ker[ae]?k?|kerek|krk|kk|bormi\w*)\b"
    r"|\b(?:ketish\w*|borish\w*|chiqish\w*)\s+(?:ker[ae]?k?|kerek|krk|kk|uchun\s+(?:taks\w*|mosh\w*|mashin\w*))\b"
    r"|\bketmoqchi\w*\b|\bbormoqchi\w*\b|\bketishga\b|\bketadigan\s*(?:taks\w*|mosh\w*|mashin\w*|odam\w*)?\s*bormi\w*\b"
    r"|\byuradigan\s*(?:taks\w*|mosh\w*|mashin\w*|odam\w*)?\s*bormi\w*\b"
    r"|\bolib\s+ketadigan\s*bormi\w*\b|\bolib\s+ketadigan\s*(?:ker[ae]?k?|kerek)\b"
    r"|\bkim\b.{0,35}\b(?:ketyap\w*|ketayap\w*|ketadi\w*|yuryap\w*|yuradi\w*|boryap\w*|boradi\w*|chiqyap\w*)\b"
    r"|\bbosh\s+joy\w*\s*(?:bormi\w*|ker[ae]?k?|kerek|kk)\b"
    r"|\b(?:pochta|posilk\w*|yuk|sumka|hujjat|xujjat|paket|dori|dostavk\w*)\s*(?:\w{0,15}\s*)?(?:bor\b|ker[ae]?k?|kerek|kk|berib\s+yubor\w*|jonatish\w*)"
    r"|\bberib\s+yuborish\w*\b"
    r"|\b(?:[1-6]|bir|bitta|ikki|uch|tort)\s*(?:ta\s*)?(?:kishi|odam|nafar|yolovchi)\s*(?:\w{0,20}\s*)?(?:bor\b|ed[iy]\b|ketish\w*|ketmoqchi\w*)"
    r"|\b(?:nujn\w*|nujen|nado|trebuet\w*)\s+(?:taks\w*|mashin\w*|avto|voditel\w*|dostavk\w*|uyexat\w*|doexat\w*|peredat\w*|otpravit\w*)\b"
    r"|\b(?:taks\w*|mashin\w*)\s+(?:nujn\w*|nado)\b"
    r"|\b(?:ishu|ischu|poishu)\s+(?:taks\w*|mashin\w*|poputk\w*|voditel\w*|avto|mesto)\b"
    r"|\b(?:kto|kto\s+nibud)\b.{0,35}\b(?:edet|poedet|vyyezj\w*|uezzh\w*|otprav\w*|zaberyot|podvez\w*)\b"
    r"|\b(?:est\s+li|imeetsya\s+li)\s+(?:taks\w*|mashin\w*|svobodn\w*\s+mest\w*)\b"
    r"|\b(?:podvez\w*|zaberite|vyzovite\s+taks\w*|peredat\s+posilk\w*|otpravit\s+posilk\w*)\b"
    r"|\b(?:[1-6]|odin|dva|tri|chetire)\s+chelovek\w*\s+(?:do\b|v\b|na\b|nado|nujno|edut)"
    r"|\b(?:need|needs|needed|want|looking\s+for|searching\s+for|find)\s+(?:a\s+|an\s+|some\s+)?(?:taxi|cab|car|ride|lift|driver|van|minivan|delivery|parcel|package)\b"
    r"|\b(?:taxi|cab|car|ride|driver|delivery)\s+(?:needed|wanted|required|please|pls|urgently|asap)\b"
    r"|\b(?:anyone|anybody|someone|who\s+is|whos)\b.{0,30}\b(?:going\s+to|heading\s+to|driving\s+to|traveling\s+to|travelling\s+to)\b"
    r"|\b(?:send|deliver|ship)\s+(?:a\s+)?(?:parcel|package|box|document|documents|cargo|item)\b"
    r"|\b(?:any\s+free\s+seats?|got\s+a\s+ride|can\s+someone\s+take\s+me|pick\s+me\s+up)\b"
    r")"
)


def extract_route_and_tags(norm: str) -> tuple[str, str, list[str]]:
    found = []
    for city, pat in REGIONS_COMPILED.items():
        m = pat.search(norm)
        if m:
            found.append((m.start(), city))
    found.sort(key=lambda x: x[0])
    cities = [c for _, c in found]

    if len(cities) >= 2:
        route = f"{cities[0]} ➡️ {cities[1]}"
    elif len(cities) == 1:
        route = cities[0]
    else:
        route = "Aniqlanmadi"

    tags = " ".join(f"#{c}" for c in cities[:3])
    return route, tags, cities


def detect_category(norm: str) -> str:
    if RE_POCHTA.search(norm):
        return "pochta"
    if RE_MASHINA.search(norm) and not RE_TAXI.search(norm):
        return "mashina"
    return "taxi"


def extract_smart_badges(raw_text: str, norm: str) -> list[str]:
    badges = []
    m_people = RE_PEOPLE.search(norm)
    if m_people:
        num = WORD_NUM_MAP.get(m_people.group(1), m_people.group(1))
        badges.append(f"👥 {num} kishi")

    norm_time = normalize_text(raw_text, keep_colon=True)
    m_time = RE_TIME.search(norm_time)
    if m_time:
        badges.append(f"⏰ {m_time.group(0).capitalize()}")

    m_price = RE_PRICE.search(norm)
    if m_price:
        badges.append(f"💵 {m_price.group(1)}")

    if RE_URGENT.search(norm):
        badges.append("⚡ Shoshilinch")
    return badges


def extract_phone(text: str) -> str | None:
    m = RE_PHONE.search(text)
    if not m:
        return None
    digits = re.sub(r"\D", "", m.group(0))
    if len(digits) == 9:
        return f"+998{digits}"
    if len(digits) == 12 and digits.startswith("998"):
        return f"+{digits}"
    if 10 <= len(digits) <= 15 and m.group(0).strip().startswith("+"):
        return f"+{digits}"
    return None


def extract_username_from_text(text: str, ignore_usernames: set[str] | None = None) -> str | None:
    """Kanal postlari va e'lon matnidan mijozning @username ini topadi."""
    ignored = {u.lower() for u in (ignore_usernames or set()) if u}
    for m in RE_MENTION.finditer(text):
        uname = m.group(1)
        low = uname.lower()
        if low in ignored:
            continue
        if low.endswith("bot") or low in ("joinchat", "addlist", "share", "s"):
            continue
        return uname
    return None


def check_ram_spam_or_dup(source_key: str, norm: str, apply_rate_limit: bool = True) -> bool:
    now = time.time()
    if len(recent_msg_cache) > 1500:
        for k in [k for k, ts in recent_msg_cache.items() if now - ts > 600]:
            del recent_msg_cache[k]

    dup_key = f"{source_key}:{norm[:70]}"
    if dup_key in recent_msg_cache and now - recent_msg_cache[dup_key] < 600:
        return True

    if apply_rate_limit:
        times = [ts for ts in user_post_times.get(source_key, []) if now - ts < 7200]
        if len(times) >= MAX_POSTS_PER_USER_2H:
            return True
        times.append(now)
        user_post_times[source_key] = times

    recent_msg_cache[dup_key] = now
    return False


# ================= 4. 4 TILLI O'ZI O'RGANADIGAN AI (SKLEARN + YENGIL FALLBACK) =================
BASE_TRAIN_DATA = [
    ("taksi kerak toshkentga", 1), ("такси керак тошкентга", 1),
    ("taksi kere fargonaga", 1), ("такси кере фарғонага", 1),
    ("taksi kera samarqandga", 1), ("такси кера самарқандга", 1),
    ("taksi bormi hozir yuradigan", 1), ("такси борми ҳозир юрадиган", 1),
    ("1 kishi bor ketishga", 1), ("тошкентга 2 киши бор", 1),
    ("2 ta odam bor samarqandga ketishimiz kerak", 1), ("бир киши бор бухорога", 1),
    ("kim ketyapti buxoroga", 1), ("ким тошкентга кетяпти", 1),
    ("yuradigan taksi bormi", 1), ("кетадиган мошина борми", 1),
    ("toshkentdan fargonaga ketishim kerak", 1), ("андижонга кетишим керак", 1),
    ("taxi kk", 1), ("такси кк", 1), ("мошна крк", 1),
    ("olib ketadigan bormi", 1), ("олиб кетадиган борми", 1),
    ("1 ta joy kerak", 1), ("бўш жой борми тошкентга", 1),
    ("ertaga ertalab ketishim kerak", 1), ("эртага эрталаб кетишимиз керак", 1),
    ("taksi qidiryapman", 1), ("мошина излаяпман", 1),
    ("pochta bor berib yuborishga", 1), ("почта бор бериб юборишга", 1),
    ("pochta kerak toshkentga", 1), ("тошкентга почта бор эди", 1),
    ("bitta sumka bor berib yuborishga", 1), ("битта сумка бор бериб юборишга", 1),
    ("yuk bor berib yuborish kerak", 1), ("юк бор жўнатиш керак", 1),
    ("dostavka kerak pochta bor", 1), ("ҳужжат бор тошкентга бериб юбораман", 1),
    ("posilka bor samarqandga", 1), ("посилка бор самарқандга", 1),
    ("dori bor berib yuborish kerak tezda", 1), ("дори бор бериб юборишга", 1),
    ("moshina kerak tezda", 1), ("мошина керак тезда", 1),
    ("moshna bormi ketishga", 1), ("мошна борми кетишга", 1),
    ("moshina kk", 1), ("машина кере", 1),
    ("bitta moshina kerak oilaviy ketamiz", 1), ("битта мошина керак 4 кишимиз", 1),
    ("labo kerak yuk tashishga", 1), ("дамас керак юк бор", 1),
    ("butun moshina kerak salon", 1), ("бутун салон керак", 1),
    ("нужно такси срочно в ташкент", 1), ("нужна машина 2 человека", 1),
    ("ищу такси до самарканда", 1), ("ищу машину в бухару", 1),
    ("кто едет в ташкент сегодня", 1), ("кто нибудь едет в фергану", 1),
    ("есть ли такси на завтра", 1), ("есть свободные места до ташкента", 1),
    ("нужно передать посылку в андижан", 1), ("надо отправить документы в ташкент", 1),
    ("нужен водитель срочно", 1), ("подвезите пожалуйста до ташкента", 1),
    ("need a taxi to tashkent urgently", 1), ("looking for a taxi to samarkand", 1),
    ("anyone going to bukhara today", 1), ("who is going to fergana tomorrow", 1),
    ("need a car for 3 people", 1), ("looking for a ride to tashkent", 1),
    ("taxi needed asap", 1), ("need to send a parcel to samarkand", 1),
    ("need delivery for small package", 1), ("any free seats to tashkent", 1),
    ("taksi bor toshkentga", 0), ("такси бор тошкентга", 0),
    ("moshina bor yuraman", 0), ("мошина бор юраман", 0),
    ("moshna bor ketamiz", 0), ("мошна бор кетамиз", 0),
    ("odam olaman 3 ta joy bor", 0), ("одам оламан 3 та бўш жой бор", 0),
    ("bosh joy bor ketamiz", 0), ("бўш жой бор ҳозир чиқамиз", 0),
    ("pochta olaman odam olaman", 0), ("почта оламан одам оламиз", 0),
    ("yuk olamiz labo bor", 0), ("юк оламиз лабо бор", 0),
    ("taksi xizmati arzon narxda", 0), ("такси хизмати арзон нархда", 0),
    ("cobalt bor konditsioner bor", 0), ("кобалт бор кондиционер бор", 0),
    ("gentra bor 4 ta bosh joy", 0), ("жентра бор 4 та жой бор", 0),
    ("har kuni qatnov bor", 0), ("ҳар куни қатнов бор", 0),
    ("беру пассажиров в ташкент", 0), ("есть свободные места еду в ташкент", 0),
    ("еду в ташкент возьму людей и посылки", 0), ("такси услуги круглосуточно", 0),
    ("taxi service available 24 7", 0), ("free seats available to samarkand", 0),
    ("i am a driver going to tashkent", 0), ("driving to bukhara 3 seats free", 0),
    ("assalomu alaykum yaxshimisiz", 0), ("ассалому алайкум яхшимисиз", 0),
    ("rahmat aka sog boling", 0), ("раҳмат ака соғ бўлинг", 0),
    ("telefon sotiladi arzon", 0), ("телефон сотилади арзон", 0),
    ("ish bor oylik yaxshi", 0), ("иш бор ойлик яхши", 0),
    ("kvartira ijaraga beriladi", 0), ("квартира ижарага берилади", 0),
    ("привет как дела", 0), ("hello how are you", 0),
]


class LightweightNBClassifier:
    def __init__(self):
        self.counts = {0: Counter(), 1: Counter()}
        self.totals = {0: 0, 1: 0}
        self.doc_counts = {0: 0, 1: 0}
        self.vocab: set[str] = set()

    @staticmethod
    def _ngrams(text: str) -> list[str]:
        grams = []
        for w in text.split():
            padded = f" {w} "
            for n in (3, 4):
                for i in range(max(0, len(padded) - n + 1)):
                    grams.append(padded[i:i + n])
            grams.append(w)
        return grams

    def fit(self, X: list[str], y: list[int]):
        self.counts = {0: Counter(), 1: Counter()}
        self.totals = {0: 0, 1: 0}
        self.doc_counts = {0: 0, 1: 0}
        self.vocab = set()
        for text, lbl in zip(X, y):
            self.doc_counts[lbl] += 1
            for g in self._ngrams(text):
                self.counts[lbl][g] += 1
                self.totals[lbl] += 1
                self.vocab.add(g)

    def predict_prob_client(self, text: str) -> float:
        grams = self._ngrams(text)
        if not grams:
            return 0.0
        v_size = max(len(self.vocab), 1)
        total_docs = max(self.doc_counts[0] + self.doc_counts[1], 1)
        scores = {}
        for c in (0, 1):
            log_p = math.log((self.doc_counts[c] + 1) / (total_docs + 2))
            denom = self.totals[c] + v_size
            for g in grams:
                log_p += math.log((self.counts[c][g] + 1) / denom)
            scores[c] = log_p
        diff = max(-30.0, min(30.0, scores[1] - scores[0]))
        return 1.0 / (1.0 + math.exp(-diff))


class SmartTaxiClassifier:
    def __init__(self):
        self.learned = self._load_learned()
        self.model = None
        self.fallback = LightweightNBClassifier()
        self.train()

    def _load_learned(self) -> list[list]:
        if os.path.exists(LEARNED_FILE):
            try:
                with open(LEARNED_FILE, "r", encoding="utf-8") as f:
                    return json.load(f)
            except Exception:
                pass
        return []

    def add_sample(self, text: str, label: int):
        self.learned.append([text, label])
        with open(LEARNED_FILE, "w", encoding="utf-8") as f:
            json.dump(self.learned, f, ensure_ascii=False, indent=2)
        self.train()

    def train(self):
        dataset = BASE_TRAIN_DATA + [(t, lbl) for t, lbl in self.learned]
        X = [normalize_text(t) for t, _ in dataset]
        y = [lbl for _, lbl in dataset]
        if SKLEARN_AVAILABLE:
            self.model = make_pipeline(
                TfidfVectorizer(analyzer="char_wb", ngram_range=(3, 5), sublinear_tf=True),
                LogisticRegression(C=3.5, max_iter=500),
            )
            self.model.fit(X, y)
        else:
            self.fallback.fit(X, y)

    def _ml_prob(self, norm: str) -> int:
        if SKLEARN_AVAILABLE and self.model is not None:
            return int(round(float(self.model.predict_proba([norm])[0][1]) * 100))
        return int(round(self.fallback.predict_prob_client(norm) * 100))

    def predict(self, norm: str) -> tuple[bool, int, str]:
        if len(norm) < 4:
            return False, 0, "Juda qisqa matn"
        if RE_HARD_DRIVER.search(norm):
            return False, 0, "Aniq haydovchi e'loni"
        if RE_STRONG_CLIENT.search(norm):
            ml = self._ml_prob(norm)
            return True, max(ml, 92), "Aniq mijoz so'rovi"
        if RE_SOFT_DRIVER.search(norm):
            return False, 5, "Haydovchi e'loni"
        prob = self._ml_prob(norm)
        if prob >= 66:
            return True, prob, "AI model tasdiqladi"
        return False, prob, "Taksi mijoziga o'xshamadi"


classifier = SmartTaxiClassifier()


# ================= 5. 3 TILLI SHOVQIN TOZALOVCHI OVOZ VA VIDEO-NOTE AI =================
async def _convert_to_clean_wav(src_path: str, wav_path: str) -> bool:
    cmd_clean = [
        "ffmpeg", "-y", "-i", src_path, "-vn",
        "-af", "highpass=f=150,lowpass=f=3800,dynaudnorm",
        "-ar", "16000", "-ac", "1", wav_path,
    ]
    proc = await asyncio.create_subprocess_exec(
        *cmd_clean, stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.PIPE
    )
    await asyncio.wait_for(proc.communicate(), timeout=20)
    if proc.returncode == 0 and os.path.exists(wav_path) and os.path.getsize(wav_path) > 100:
        return True

    cmd_plain = ["ffmpeg", "-y", "-i", src_path, "-vn", "-ar", "16000", "-ac", "1", wav_path]
    proc2 = await asyncio.create_subprocess_exec(
        *cmd_plain, stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.PIPE
    )
    _, err = await asyncio.wait_for(proc2.communicate(), timeout=20)
    if proc2.returncode != 0:
        log.error(f"[VOICE FFMPEG XATO] {err.decode(errors='ignore')[:180]}")
        return False
    return os.path.exists(wav_path)


async def transcribe_media(media_path: str) -> str:
    if not recognizer or not FFMPEG_AVAILABLE:
        return ""
    async with voice_semaphore:
        wav_path = media_path + ".wav"
        try:
            if not await _convert_to_clean_wav(media_path, wav_path):
                return ""

            def _stt() -> str:
                with sr.AudioFile(wav_path) as source:
                    audio = recognizer.record(source)
                for lang in ("uz-UZ", "ru-RU", "en-US"):
                    try:
                        txt = recognizer.recognize_google(audio, language=lang)
                        if txt and len(txt.strip()) >= 3:
                            return txt.strip()
                    except sr.UnknownValueError:
                        continue
                    except sr.RequestError as e:
                        log.error(f"[VOICE STT TARMOQ XATO] {e}")
                        return ""
                return ""

            result = await asyncio.to_thread(_stt)
            log.info(f"[VOICE NATIJA] '{result}'" if result else "[VOICE NATIJA] Ovoz tushunilmadi")
            return result
        except Exception as e:
            log.error(f"[VOICE XATO] {e}")
            return ""
        finally:
            if os.path.exists(wav_path):
                os.remove(wav_path)


# ================= 6. BOT API VA PREMIUM KARTA DIZAYNI =================
async def bot_api(method: str, payload: dict) -> dict:
    url = f"https://api.telegram.org/bot{BOT_TOKEN}/{method}"
    try:
        async with http_session.post(url, json=payload, timeout=aiohttp.ClientTimeout(total=40)) as resp:
            return await resp.json()
    except Exception as e:
        log.error(f"Bot API [{method}] xato: {e}")
        return {"ok": False, "description": str(e)}


async def bot_download_file(file_id: str, dst_path: str) -> bool:
    info = await bot_api("getFile", {"file_id": file_id})
    if not info.get("ok"):
        return False
    file_path = info["result"]["file_path"]
    url = f"https://api.telegram.org/file/bot{BOT_TOKEN}/{file_path}"
    try:
        async with http_session.get(url, timeout=aiohttp.ClientTimeout(total=30)) as resp:
            if resp.status == 200:
                with open(dst_path, "wb") as f:
                    f.write(await resp.read())
                return True
    except Exception as e:
        log.error(f"Bot fayl yuklashda xato: {e}")
    return False


async def bot_send_document(chat_id: int, filename: str, file_bytes: bytes, caption: str):
    url = f"https://api.telegram.org/bot{BOT_TOKEN}/sendDocument"
    form = aiohttp.FormData()
    form.add_field("chat_id", str(chat_id))
    form.add_field("caption", caption)
    form.add_field("parse_mode", "HTML")
    form.add_field("document", file_bytes, filename=filename, content_type="text/csv")
    try:
        async with http_session.post(url, data=form, timeout=aiohttp.ClientTimeout(total=30)) as resp:
            return await resp.json()
    except Exception as e:
        log.error(f"Document yuborishda xato: {e}")
        return {"ok": False}


async def register_bot_commands():
    await bot_api("setMyCommands", {
        "commands": [
            {"command": "monitoring", "description": "📊 Kunlik va oylik tahlil paneli"},
            {"command": "settings", "description": "⚙️ Filtrlar va jonli sozlamalar"},
            {"command": "export", "description": "📥 Excel (CSV) hisobot yuklash"},
            {"command": "help", "description": "ℹ️ Barcha buyruqlar va qo'llanma"},
        ]
    })


def clean_keyboard(rows: list[list[dict]]) -> dict:
    cleaned = [
        [{k: v for k, v in btn.items() if v is not None} for btn in row]
        for row in rows if row
    ]
    return {"inline_keyboard": cleaned}


def build_order_post_html(
    order_id: int,
    source_type: str,
    category: str,
    full_name: str,
    user_id: int,
    username: str | None,
    phone: str | None,
    source_title: str,
    route: str,
    tags: str,
    badges: list[str],
    original_text: str,
    is_voice: bool,
    confidence: int,
    now_str: str,
) -> str:
    cat_icon, cat_label = CATEGORY_META.get(category, ("🚕", "Taksi"))
    safe_name = html.escape(full_name)
    safe_source = html.escape(source_title)
    safe_text = html.escape(original_text[:600])

    if user_id > 0:
        mention = f'<a href="tg://user?id={user_id}">{safe_name}</a>'
        id_row = f"┣ 🆔 <b>ID:</b> <code>{user_id}</code>\n"
        tg_line = f"@{username}" if username else f'<a href="tg://user?id={user_id}">ID orqali ochish</a>'
    else:
        mention = safe_name
        id_row = ""
        tg_line = f"@{username}" if username else "<i>Post ichida ko'rsatilmagan</i>"

    source_row = (
        f"┣ 📢 <b>Kanal:</b> {safe_source}\n"
        if source_type == "channel"
        else f"┣ 👥 <b>Guruh:</b> {safe_source}\n"
    )
    phone_line = phone if phone else "<i>Ko'rsatilmagan</i>"
    voice_badge = "🎙 <b>Ovozli xabar</b>  •  " if is_voice else ""
    badges_row = f"┣ ✨ <b>Tafsilot:</b> {' • '.join(badges)}\n" if badges else ""
    tags_row = f"🏷 #{cat_label} {tags}".strip()

    return (
        f"🟢 <b>YANGI BUYURTMA</b>  <code>#{order_id}</code>\n"
        f"┏━━━━━━━━━━━━━━━━━━\n"
        f"┣ {cat_icon} <b>Toifa:</b> {cat_label}  <i>({confidence}%)</i>\n"
        f"┣ 🗺 <b>Yo'nalish:</b> <b>{html.escape(route)}</b>\n"
        f"{badges_row}"
        f"┣ 👤 <b>Mijoz:</b> {mention}\n"
        f"{id_row}"
        f"┣ 🔗 <b>Telegram:</b> {tg_line}\n"
        f"┣ 📱 <b>Telefon:</b> {phone_line}\n"
        f"{source_row}"
        f"┗ 🕒 <b>Vaqt:</b> {now_str}\n\n"
        f"{voice_badge}💬 <b>Xabar matni:</b>\n"
        f"<blockquote>{safe_text}</blockquote>\n"
        f"{tags_row}"
    )


async def publish_order(
    order_id: int,
    source_type: str,
    category: str,
    full_name: str,
    username: str | None,
    user_id: int,
    phone: str | None,
    original_text: str,
    source_title: str,
    msg_link: str | None,
    route: str,
    tags: str,
    badges: list[str],
    is_voice: bool,
    confidence: int,
):
    now_str = datetime.now(UZB_TZ).strftime("%H:%M | %d.%m.%Y")
    post_html = build_order_post_html(
        order_id, source_type, category, full_name, user_id, username, phone,
        source_title, route, tags, badges, original_text, is_voice, confidence, now_str,
    )

    rows = []

    # 1-qator: Lichkaga yozish (Username yoki faqat haqiqiy User ID bo'lsa)
    if username:
        rows.append([{"text": "🔵 Lichkaga yozish", "url": f"https://t.me/{username}", "style": "primary"}])
    elif user_id > 0:
        rows.append([{"text": "🔵 Lichkaga yozish", "url": f"tg://user?id={user_id}", "style": "primary"}])

    # 2-qator: Asl xabar/postni ko'rish + 1-bosishda AI o'rgatish
    mid_row = []
    if msg_link:
        btn_label = "🟠 Kanaldagi postni ko'rish" if source_type == "channel" else "🟠 Guruhdagi xabarni ko'rish"
        mid_row.append({"text": btn_label, "url": msg_link})
    mid_row.append({"text": "❌ Haydovchi", "callback_data": f"rej:{order_id}", "style": "danger"})
    rows.append(mid_row)

    # 3-qator (eng pastda): Oldim tugmasi
    rows.append([{"text": "🟢 Oldim", "callback_data": f"take:{order_id}", "style": "success"}])

    payload = {
        "chat_id": TARGET_CHANNEL,
        "text": post_html,
        "parse_mode": "HTML",
        "reply_markup": clean_keyboard(rows),
        "disable_web_page_preview": True,
    }

    res = await bot_api("sendMessage", payload)

    if not res.get("ok") and any(
        err in res.get("description", "")
        for err in ("BUTTON_USER_INVALID", "BUTTON_USER_PRIVACY_RESTRICTED")
    ):
        fallback_rows = [
            [b for b in r if "tg://user?id=" not in b.get("url", "")]
            for r in rows
        ]
        payload["reply_markup"] = clean_keyboard(fallback_rows)
        res = await bot_api("sendMessage", payload)

    if res.get("ok"):
        msg_id = res["result"]["message_id"]
        db.attach_channel_message(order_id, msg_id, post_html)
        src_lbl = "KANAL" if source_type == "channel" else "GURUH"
        kind = "VOICE" if is_voice else "TEXT"
        log.info(f"[#{order_id} | {src_lbl} | {kind} | {category.upper()}] {full_name} | {route}")
    else:
        log.error(f"[BOT XATO] {res}")


# ================= 7. GURUH VA KANAL XABARLARINI QAYTA ISHLASH =================
async def process_candidate_text(event, is_channel_post: bool, text: str, is_voice: bool):
    if not text or len(text.strip()) < 4:
        return

    norm = normalize_text(text)

    # 1. 4 tilli AI filtri
    is_cli, confidence, _ = classifier.predict(norm)
    if not is_cli:
        return

    # 2. Toifa filtri
    category = detect_category(norm)
    if settings_cache.get(f"cat_{category}", "1") != "1":
        return

    # 3. Hudud filtri
    route, tags, cities = extract_route_and_tags(norm)
    region_flt = settings_cache.get("region_filter", "ALL")
    if region_flt != "ALL" and region_flt not in cities:
        return

    # 4. Manba (guruh yoki kanal) ma'lumotlarini olish
    if event.chat_id in chat_cache:
        source_title, chat_username = chat_cache[event.chat_id]
    else:
        chat = await event.get_chat()
        source_title = getattr(chat, "title", "Kanal" if is_channel_post else "Guruh")
        chat_username = getattr(chat, "username", None)
        chat_cache[event.chat_id] = (source_title, chat_username)

    # 5. Yuboruvchi (real user yoki kanal posti) ni aniqlash
    sender = await event.get_sender()
    is_real_user = isinstance(sender, User)

    if is_real_user:
        if getattr(sender, "bot", False) or sender.id in blacklist_cache:
            return
        client_id = sender.id
        first_name = sender.first_name or ""
        last_name = sender.last_name or ""
        full_name = f"{first_name} {last_name}".strip() or "Noma'lum"
        username = sender.username or extract_username_from_text(text, ignore_usernames={chat_username})
        final_phone = extract_phone(text) or extract_phone(sender.phone or "")

        # Guruh foydalanuvchisi uchun dublikat + dispetcher himoyasi
        if check_ram_spam_or_dup(f"u:{client_id}", norm, apply_rate_limit=True):
            return
    else:
        # Kanal posti (yoki anonim admin)
        client_id = 0
        username = extract_username_from_text(text, ignore_usernames={chat_username})
        final_phone = extract_phone(text)
        full_name = f"@{username}" if username else f"{source_title} (E'lon)"

        # Kanal postida dispetcher limiti YO'Q — faqat 10 daqiqalik dublikat himoyasi
        dedup_key = f"c:{final_phone or username or event.chat_id}"
        if check_ram_spam_or_dup(dedup_key, norm, apply_rate_limit=False):
            return

    if chat_username:
        msg_link = f"https://t.me/{chat_username}/{event.id}"
    else:
        raw_id = str(event.chat_id).replace("-100", "")
        msg_link = f"https://t.me/c/{raw_id}/{event.id}"

    badges = extract_smart_badges(text, norm)
    source_type = "channel" if is_channel_post else "group"

    order_id = db.create_order({
        "source_chat_id": event.chat_id,
        "source_msg_id": event.id,
        "source_type": source_type,
        "client_id": client_id,
        "client_name": full_name,
        "client_username": username,
        "phone": final_phone,
        "group_title": source_title,
        "msg_link": msg_link,
        "original_text": text,
        "route": route,
        "category": category,
        "is_voice": is_voice,
        "confidence": confidence,
    })

    await publish_order(
        order_id, source_type, category, full_name, username, client_id, final_phone,
        text, source_title, msg_link, route, tags, badges, is_voice, confidence,
    )


async def process_voice_background(event, is_channel_post: bool):
    duration = (getattr(event.file, "duration", 0) or 0) if event.file else 0
    kind = "VIDEO-NOTE" if event.video_note else "VOICE"
    src = "KANAL" if is_channel_post else "GURUH"
    log.info(f"[{src} {kind} KELDI] Chat: {event.chat_id} | Davomiyligi: {duration}s")

    if duration > MAX_VOICE_SECONDS:
        log.info(f"[{kind} O'TKAZILDI] {duration}s > {MAX_VOICE_SECONDS}s")
        return

    suffix = ".mp4" if event.video_note else ".ogg"
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(suffix=suffix, delete=False) as tf:
            tmp_path = tf.name
        await event.download_media(file=tmp_path)
        text = await transcribe_media(tmp_path)
        if text:
            await process_candidate_text(event, is_channel_post, text, is_voice=True)
    except Exception as e:
        log.error(f"[{kind} XATO] {e}")
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.remove(tmp_path)


@client.on(events.NewMessage())
async def source_message_handler(event):
    if settings_cache.get("active") != "1":
        return
    if event.is_private or event.chat_id == TARGET_CHANNEL:
        return

    is_channel_post = bool(event.is_channel and not event.is_group)
    if not (event.is_group or is_channel_post):
        return

    # Guruhlarda o'zimizning chiqayotgan xabarlarimizni o'tkazib yuborish
    if event.out and not is_channel_post:
        return

    if is_channel_post and settings_cache.get("listen_channels", "1") != "1":
        return

    if event.chat_id in muted_chats_cache:
        return

    if not is_channel_post and event.sender_id in blacklist_cache:
        return

    text = (event.raw_text or "").strip()
    if text:
        await process_candidate_text(event, is_channel_post, text, is_voice=False)
        return

    if (event.voice or event.video_note or event.audio) and settings_cache.get("voice") == "1":
        if recognizer and FFMPEG_AVAILABLE:
            asyncio.create_task(process_voice_background(event, is_channel_post))


# ================= 8. MONITORING VA BOSHQARUV PANELI =================
def make_bar(part: int, total: int, length: int = 8) -> str:
    if total <= 0:
        return "░" * length
    filled = round((part / total) * length)
    return "█" * filled + "░" * (length - filled)


def get_panel_keyboard(tab: str) -> dict:
    def m(t: str, lbl: str) -> str:
        return f"• {lbl} •" if tab == t else lbl

    if tab == "settings":
        st = lambda k: "🟢" if settings_cache.get(k, "1") == "1" else "🔴"
        reg = settings_cache.get("region_filter", "ALL")
        return clean_keyboard([
            [{"text": f"{st('active')} Tizim: {'ISHLAYAPTI' if settings_cache.get('active') == '1' else 'PAUZADA'}", "callback_data": "tog:active", "style": "primary"}],
            [
                {"text": f"{st('cat_taxi')} Taksi", "callback_data": "tog:cat_taxi"},
                {"text": f"{st('cat_pochta')} Pochta", "callback_data": "tog:cat_pochta"},
                {"text": f"{st('cat_mashina')} Mashina", "callback_data": "tog:cat_mashina"},
            ],
            [
                {"text": f"{st('listen_channels')} Kanallar", "callback_data": "tog:listen_channels"},
                {"text": f"{st('voice')} Ovoz AI", "callback_data": "tog:voice"},
                {"text": f"🗺 {reg}", "callback_data": "tog:region"},
            ],
            [
                {"text": "📥 Excel (CSV)", "callback_data": "act:export"},
                {"text": "⬅️ Monitoring", "callback_data": "mon:day", "style": "success"},
            ],
        ])

    return clean_keyboard([
        [
            {"text": m("day", "📅 Kunlik"), "callback_data": "mon:day", "style": "primary" if tab == "day" else None},
            {"text": m("month", "📆 Oylik"), "callback_data": "mon:month", "style": "primary" if tab == "month" else None},
            {"text": m("all", "📊 Umumiy"), "callback_data": "mon:all", "style": "primary" if tab == "all" else None},
        ],
        [
            {"text": m("groups", "👥 Manba/Yo'nalish"), "callback_data": "mon:groups"},
            {"text": m("hours", "⏰ Pik soatlar"), "callback_data": "mon:hours"},
        ],
        [
            {"text": "⚙️ Sozlamalar", "callback_data": "mon:settings"},
            {"text": "🔄 Yangilash", "callback_data": f"mon:{tab}", "style": "success"},
        ],
    ])


def render_panel_text(tab: str) -> str:
    now = datetime.now(UZB_TZ)
    day_start = now.replace(hour=0, minute=0, second=0, microsecond=0).timestamp()
    month_start = now.replace(day=1, hour=0, minute=0, second=0, microsecond=0).timestamp()
    updated_at = now.strftime("%H:%M:%S")

    if tab == "settings":
        status_txt = "🟢 FAOL" if settings_cache.get("active") == "1" else "🔴 PAUZADA"
        ch_txt = "🟢 Faol" if settings_cache.get("listen_channels", "1") == "1" else "🔴 O'chiq"
        ai_engine = "Scikit-Learn ML + 4-Til NLP" if SKLEARN_AVAILABLE else "Yengil Python AI + 4-Til NLP"
        voice_ok = "✅ Tayyor (uz/ru/en)" if (recognizer and FFMPEG_AVAILABLE) else "⚠️ ffmpeg / SpeechRecognition yo'q"
        return (
            f"⚙️ <b>SHAXSIY BOSHQARUV PANELI</b>\n"
            f"┏━━━━━━━━━━━━━━━━━━\n"
            f"┣ 📡 <b>Holat:</b> {status_txt}\n"
            f"┣ 📢 <b>Kanallarni kuzatish:</b> {ch_txt}\n"
            f"┣ 🤖 <b>AI Dvigatel:</b> {ai_engine}\n"
            f"┣ 🎙 <b>Ovoz AI:</b> {voice_ok}\n"
            f"┣ 🗺 <b>Hudud filtri:</b> <b>{settings_cache.get('region_filter', 'ALL')}</b>\n"
            f"┣ 🧠 <b>O'rgangan:</b> {len(classifier.learned)} ta namuna\n"
            f"┣ 🚫 <b>Bloklangan:</b> {len(blacklist_cache)} kishi\n"
            f"┗ 🔕 <b>O'chirilgan chat:</b> {len(muted_chats_cache)} ta\n\n"
            f"💬 <b>Lichka salomi:</b> <i>{html.escape(settings_cache.get('dm_template', ''))}</i>\n"
            f"📣 <b>Guruh javobi:</b> <i>{html.escape(settings_cache.get('group_reply_template', ''))}</i>\n\n"
            f"💡 <i>Sinov uchun istalgan matn yoki ovozli xabarni shu yerga yuboring.</i>"
        )

    if tab in ("day", "month", "all"):
        if tab == "day":
            title = f"📅 KUNLIK MONITORING  •  {now.strftime('%d.%m.%Y')}"
            start_ts = day_start
        elif tab == "month":
            title = f"📆 OYLIK MONITORING  •  {now.strftime('%m.%Y')}"
            start_ts = month_start
        else:
            title = "📊 UMUMIY MONITORING  •  BARCHA VAQT"
            start_ts = 0.0

        s = db.get_period_analytics(start_ts)
        rej = db.get_rejected_count(start_ts)
        tot = s["total"]
        grp_cnt = max(0, tot - s["channel_cnt"])
        conv = round((s["taken"] / tot) * 100, 1) if tot > 0 else 0.0

        extra = ""
        if tab == "month":
            avg_day = round(tot / max(now.day, 1), 1)
            trend = db.get_last_7_days_trend()
            trend_str = " | ".join(f"{d}:{c}" for d, c in trend)
            extra = (
                f"\n📈 <b>Kunlik o'rtacha:</b> {avg_day} ta\n"
                f"📉 <b>Oxirgi 7 kun:</b> <code>{trend_str}</code>\n"
            )

        return (
            f"<b>{title}</b>\n"
            f"┏━━━━━━━━━━━━━━━━━━\n"
            f"┣ 📥 <b>Topilgan mijozlar:</b> <b>{tot} ta</b>\n"
            f"┣ ✅ <b>Siz olgan:</b> <b>{s['taken']} ta</b>  <i>({conv}%)</i>\n"
            f"┣ ⏳ <b>Ochiq:</b> {s['open_cnt']} ta\n"
            f"┣ 📡 <b>Manba:</b> 👥 {grp_cnt} guruh  •  📢 {s['channel_cnt']} kanal\n"
            f"┣ 🎙 <b>Ovoz/Video dan:</b> {s['voice_cnt']} ta\n"
            f"┗ ❌ <b>Haydovchi (rad):</b> {rej} ta\n\n"
            f"<b>Toifalar tahlili:</b>\n"
            f"🚕 Taksi    <code>{make_bar(s['taxi_cnt'], tot)}</code> <b>{s['taxi_cnt']}</b>\n"
            f"📦 Pochta   <code>{make_bar(s['pochta_cnt'], tot)}</code> <b>{s['pochta_cnt']}</b>\n"
            f"🚗 Mashina  <code>{make_bar(s['mashina_cnt'], tot)}</code> <b>{s['mashina_cnt']}</b>\n"
            f"{extra}\n"
            f"🕒 <i>Yangilandi: {updated_at}</i>"
        )

    if tab == "hours":
        peaks = db.get_peak_hours(month_start)
        max_c = peaks[0][1] if peaks else 1
        h_lines = "\n".join(
            f"⏰ <code>{h:02d}:00–{(h+1)%24:02d}:00</code>  <code>{make_bar(c, max_c)}</code>  <b>{c} ta</b>"
            for h, c in peaks
        ) or "<i>Hali yetarli ma'lumot yo'q</i>"
        return (
            f"<b>⏰ ENG SERDAROMAD SOATLAR (SHU OY)</b>\n"
            f"━━━━━━━━━━━━━━━━━━\n"
            f"{h_lines}\n\n"
            f"🕒 <i>Yangilandi: {updated_at}</i>"
        )

    sources, routes = db.get_top_sources_and_routes(month_start)
    s_lines = "\n".join(
        f"{i+1}. {'📢' if r['source_type'] == 'channel' else '👥'} {html.escape(r['group_title'])} — <b>{r['cnt']} ta</b> (<code>{r['source_chat_id']}</code>)"
        for i, r in enumerate(sources)
    ) or "<i>Hali ma'lumot yo'q</i>"

    r_lines = "\n".join(
        f"{i+1}. {html.escape(r['route'])} — <b>{r['cnt']} ta</b>"
        for i, r in enumerate(routes)
    ) or "<i>Hali ma'lumot yo'q</i>"

    return (
        f"<b>👥 TOP GURUH/KANALLAR VA YO'NALISHLAR (SHU OY)</b>\n"
        f"━━━━━━━━━━━━━━━━━━\n"
        f"<b>Eng faol manbalar:</b>\n{s_lines}\n\n"
        f"<b>Eng ko'p so'ralgan yo'nalishlar:</b>\n{r_lines}\n\n"
        f"<i>Guruh/kanalni o'chirish:</i> <code>/mute ID</code>\n"
        f"🕒 <i>Yangilandi: {updated_at}</i>"
    )


def format_ai_test_report(raw_text: str, from_voice: bool = False) -> str:
    norm = normalize_text(raw_text)
    is_cli, conf, reason = classifier.predict(norm)
    cat = detect_category(norm)
    route, tags, _ = extract_route_and_tags(norm)
    badges = extract_smart_badges(raw_text, norm)
    phone = extract_phone(raw_text)
    uname = extract_username_from_text(raw_text)
    verdict = "🟢 MIJOZ (Kanalga tushadi)" if is_cli else "🔴 HAYDOVCHI / KERAKSIZ (Bloklanadi)"
    src = "🎙 Ovozdan o'qildi" if from_voice else "⌨️ Matn"
    return (
        f"🧪 <b>AI JONLI SINOV ({src})</b>\n"
        f"┏━━━━━━━━━━━━━━━━━━\n"
        f"┣ 📌 <b>Qaror:</b> {verdict}\n"
        f"┣ 💡 <b>Sabab:</b> {reason} <i>({conf}%)</i>\n"
        f"┣ 📂 <b>Toifa:</b> {CATEGORY_META[cat][0]} {CATEGORY_META[cat][1]}\n"
        f"┣ 🗺 <b>Yo'nalish:</b> {route} {tags}\n"
        f"┣ 🔗 <b>Topilgan @username:</b> {('@' + uname) if uname else 'Yoq'}\n"
        f"┣ 📱 <b>Telefon:</b> {phone or 'Yoq'}\n"
        f"┗ ✨ <b>Tafsilot:</b> {', '.join(badges) if badges else 'Yoq'}\n\n"
        f"💬 <b>Matn:</b> <blockquote>{html.escape(raw_text[:300])}</blockquote>"
    )


# ================= 9. BOT CALLBACK VA EGASI BUYRUQLARI =================
async def handle_callback(cb: dict):
    cb_id = cb["id"]
    data = cb.get("data", "")
    user_id = cb["from"]["id"]

    if user_id != OWNER_ID:
        await bot_api("answerCallbackQuery", {
            "callback_query_id": cb_id,
            "text": "⛔ Bu shaxsiy tizim, faqat egasi ishlata oladi.",
            "show_alert": True,
        })
        return

    if data.startswith("mon:"):
        tab = data.split(":")[1]
        msg = cb["message"]
        await bot_api("editMessageText", {
            "chat_id": msg["chat"]["id"],
            "message_id": msg["message_id"],
            "text": render_panel_text(tab),
            "parse_mode": "HTML",
            "reply_markup": get_panel_keyboard(tab),
        })
        await bot_api("answerCallbackQuery", {"callback_query_id": cb_id})
        return

    if data.startswith("tog:"):
        key = data.split(":")[1]
        if key == "region":
            regions_list = ["ALL"] + list(REGIONS_RAW.keys())
            cur = settings_cache.get("region_filter", "ALL")
            nxt = regions_list[(regions_list.index(cur) + 1) % len(regions_list)] if cur in regions_list else "ALL"
            db.set_setting("region_filter", nxt)
        else:
            new_val = "0" if settings_cache.get(key, "1") == "1" else "1"
            db.set_setting(key, new_val)

        msg = cb["message"]
        await bot_api("editMessageText", {
            "chat_id": msg["chat"]["id"],
            "message_id": msg["message_id"],
            "text": render_panel_text("settings"),
            "parse_mode": "HTML",
            "reply_markup": get_panel_keyboard("settings"),
        })
        await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "✅ Saqlandi"})
        return

    if data == "act:export":
        await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "📥 Tayyorlanmoqda..."})
        csv_data = db.export_csv_bytes()
        fname = f"taxi_hisobot_{datetime.now(UZB_TZ).strftime('%Y%m%d_%H%M')}.csv"
        await bot_send_document(OWNER_ID, fname, csv_data, "📊 <b>Barcha mijozlar bazasi (Excel CSV)</b>")
        return

    # KANALDA "🟢 OLDIM" TUGMASI
    if data.startswith("take:"):
        order_id = int(data.split(":")[1])
        taken_at = datetime.now(UZB_TZ).strftime("%H:%M")
        order = db.mark_taken(order_id, taken_at)
        if not order:
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Allaqachon olingan."})
            return

        await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": f"✅ #{order_id} olindi!"})

        old_html = order["post_html"] or ""
        new_html = old_html.replace(
            f"🟢 <b>YANGI BUYURTMA</b>  <code>#{order_id}</code>",
            f"🔴 <b>BUYURTMA OLINDI</b>  <code>#{order_id}</code>",
        )
        new_html += f"\n\n✅ <b>Olindi</b>  •  🕒 {taken_at}"

        await bot_api("editMessageText", {
            "chat_id": TARGET_CHANNEL,
            "message_id": order["channel_msg_id"],
            "text": new_html,
            "parse_mode": "HTML",
            "reply_markup": {"inline_keyboard": []},
            "disable_web_page_preview": True,
        })

        has_uid = (order["client_id"] or 0) > 0
        c_mention = (
            f'<a href="tg://user?id={order["client_id"]}">{html.escape(order["client_name"])}</a>'
            if has_uid else html.escape(order["client_name"])
        )
        id_row = f"┣ 🆔 <b>ID:</b> <code>{order['client_id']}</code>\n" if has_uid else ""
        src_lbl = "📢 Kanal" if order["source_type"] == "channel" else "👥 Guruh"

        dm_text = (
            f"✅ <b>BUYURTMA #{order_id} SIZDA</b>\n"
            f"┏━━━━━━━━━━━━━━━━━━\n"
            f"┣ 👤 <b>Mijoz:</b> {c_mention}\n"
            f"{id_row}"
            f"┣ 🔗 <b>Telegram:</b> {('@' + order['client_username']) if order['client_username'] else 'Yoq'}\n"
            f"┣ 📱 <b>Telefon:</b> {order['phone'] or 'Korsatilmagan'}\n"
            f"┣ {src_lbl}: {html.escape(order['group_title'])}\n"
            f"┗ 🗺 <b>Yo'nalish:</b> {html.escape(order['route'])}\n\n"
            f"💬 <b>Xabar:</b>\n<blockquote>{html.escape(order['original_text'][:400])}</blockquote>"
        )
        action_rows = []
        if has_uid or order["client_username"]:
            action_rows.append([
                {"text": "⚡ Lichkaga salom yuborish (Userbot)", "callback_data": f"dm:{order_id}", "style": "primary"}
            ])
        if order["source_type"] != "channel" and order["source_chat_id"] and order["source_msg_id"]:
            action_rows.append([
                {"text": "💬 Guruhda javob berish (Reply)", "callback_data": f"rep:{order_id}", "style": "success"}
            ])

        dm_payload = {
            "chat_id": OWNER_ID,
            "text": dm_text,
            "parse_mode": "HTML",
        }
        if action_rows:
            dm_payload["reply_markup"] = clean_keyboard(action_rows)

        await bot_api("sendMessage", dm_payload)
        log.info(f"[#{order_id} OLINDI]")
        return

    # KANALDA "❌ HAYDOVCHI"
    if data.startswith("rej:"):
        order_id = int(data.split(":")[1])
        order = db.mark_rejected(order_id)
        if order:
            await bot_api("deleteMessage", {
                "chat_id": TARGET_CHANNEL,
                "message_id": order["channel_msg_id"],
            })
            classifier.add_sample(order["original_text"], 0)
            strikes = db.record_reject_strike(order["client_id"] or 0)
            note = " + Qora ro'yxatga qo'shildi!" if strikes >= 2 else ""
            await bot_api("answerCallbackQuery", {
                "callback_query_id": cb_id,
                "text": f"🧠 O'chirildi va AI o'rgandi!{note}",
            })
            log.info(f"[#{order_id} RAD ETILDI -> AI O'RGANDI] strikes={strikes}")
        return

    # USERBOT ORQALI MIJOZ LICHKASIGA YOZISH (ID YOKI @USERNAME BO'YICHA)
    if data.startswith("dm:"):
        order_id = int(data.split(":")[1])
        order = db.get_order(order_id)
        if not order:
            return
        target = order["client_id"] if (order["client_id"] or 0) > 0 else order["client_username"]
        if not target:
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Mijoz ID/username topilmadi.", "show_alert": True})
            return
        try:
            await client.send_message(target, settings_cache.get("dm_template", DEFAULT_SETTINGS["dm_template"]))
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "✅ Lichkasiga yuborildi!"})
            log.info(f"[USERBOT DM] #{order_id} -> {target}")
        except (FloodWaitError, PeerFloodError):
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "⚠️ Telegram limit qo'ydi, biroz kuting.", "show_alert": True})
        except UserIsBlockedError:
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "⚠️ Mijoz lichkasini yopgan.", "show_alert": True})
        except Exception as e:
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": f"Xato: {str(e)[:120]}", "show_alert": True})
        return

    # USERBOT ORQALI GURUHDA REPLY QILISH
    if data.startswith("rep:"):
        order_id = int(data.split(":")[1])
        order = db.get_order(order_id)
        if not order or not order["source_chat_id"] or order["source_type"] == "channel":
            return
        try:
            await client.send_message(
                order["source_chat_id"],
                settings_cache.get("group_reply_template", DEFAULT_SETTINGS["group_reply_template"]),
                reply_to=order["source_msg_id"],
            )
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "✅ Guruhda javob yozildi!"})
            log.info(f"[USERBOT REPLY] #{order_id} -> chat {order['source_chat_id']}")
        except Exception as e:
            await bot_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": f"Xato: {str(e)[:120]}", "show_alert": True})
        return


async def handle_owner_message(msg: dict):
    if msg.get("from", {}).get("id") != OWNER_ID:
        return
    chat_id = msg["chat"]["id"]

    voice_obj = msg.get("voice") or msg.get("video_note") or msg.get("audio")
    if voice_obj:
        if not (recognizer and FFMPEG_AVAILABLE):
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "⚠️ Serverda ffmpeg yoki SpeechRecognition o'rnatilmagan."})
            return
        tmp_path = None
        try:
            with tempfile.NamedTemporaryFile(suffix=".ogg", delete=False) as tf:
                tmp_path = tf.name
            if await bot_download_file(voice_obj["file_id"], tmp_path):
                spoken = await transcribe_media(tmp_path)
                if spoken:
                    await bot_api("sendMessage", {
                        "chat_id": chat_id,
                        "text": format_ai_test_report(spoken, from_voice=True),
                        "parse_mode": "HTML",
                    })
                else:
                    await bot_api("sendMessage", {"chat_id": chat_id, "text": "🎙 Ovoz tushunilmadi (shovqinli yoki juda past)."})
        finally:
            if tmp_path and os.path.exists(tmp_path):
                os.remove(tmp_path)
        return

    text = (msg.get("text") or "").strip()
    if not text:
        return

    if not text.startswith("/"):
        await bot_api("sendMessage", {
            "chat_id": chat_id,
            "text": format_ai_test_report(text, from_voice=False),
            "parse_mode": "HTML",
        })
        return

    if text in ("/start", "/monitoring", "/stats", "/panel"):
        await bot_api("sendMessage", {
            "chat_id": chat_id,
            "text": render_panel_text("day"),
            "parse_mode": "HTML",
            "reply_markup": get_panel_keyboard("day"),
        })
    elif text == "/settings":
        await bot_api("sendMessage", {
            "chat_id": chat_id,
            "text": render_panel_text("settings"),
            "parse_mode": "HTML",
            "reply_markup": get_panel_keyboard("settings"),
        })
    elif text == "/help":
        await bot_api("sendMessage", {
            "chat_id": chat_id,
            "text": (
                "📖 <b>TAXI PRO — QO'LLANMA</b>\n"
                "━━━━━━━━━━━━━━━━━━\n"
                "• <code>/monitoring</code> — Kunlik, oylik va umumiy tahlil\n"
                "• <code>/settings</code> — Tizim, kanallar, toifa, ovoz va hudud filtri\n"
                "• <code>/export</code> — Excel (CSV) hisobot yuklash\n"
                "• <code>/matn ...</code> — Lichka salom matnini o'zgartirish\n"
                "• <code>/javob ...</code> — Guruh javob matnini o'zgartirish\n"
                "• <code>/hudud Toshkent</code> (yoki <code>ALL</code>) — Hudud filtri\n"
                "• <code>/train_client ...</code> / <code>/train_driver ...</code> — AI o'rgatish\n"
                "• <code>/ban ID</code> / <code>/unban ID</code> — Foydalanuvchini bloklash\n"
                "• <code>/mute ID</code> / <code>/unmute ID</code> — Guruh yoki kanalni o'chirish\n\n"
                "🧪 <i>Sinov uchun botga istalgan matn yoki ovozli xabar yuboring!</i>"
            ),
            "parse_mode": "HTML",
        })
    elif text == "/export":
        csv_data = db.export_csv_bytes()
        fname = f"taxi_hisobot_{datetime.now(UZB_TZ).strftime('%Y%m%d_%H%M')}.csv"
        await bot_send_document(chat_id, fname, csv_data, "📊 <b>Barcha mijozlar bazasi (Excel CSV)</b>")
    elif text.startswith("/test "):
        sample = text.removeprefix("/test ").strip()
        await bot_api("sendMessage", {
            "chat_id": chat_id,
            "text": format_ai_test_report(sample, from_voice=False),
            "parse_mode": "HTML",
        })
    elif text.startswith("/matn "):
        val = text.removeprefix("/matn ").strip()
        if val:
            db.set_setting("dm_template", val)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "✅ Lichka salom matni saqlandi!"})
    elif text.startswith("/javob "):
        val = text.removeprefix("/javob ").strip()
        if val:
            db.set_setting("group_reply_template", val)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "✅ Guruh javob matni saqlandi!"})
    elif text.startswith("/hudud "):
        reg = text.removeprefix("/hudud ").strip()
        matched = "ALL" if reg.upper() == "ALL" else next((r for r in REGIONS_RAW if r.lower() == reg.lower()), None)
        if matched:
            db.set_setting("region_filter", matched)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"🗺 Hudud filtri: <b>{matched}</b>", "parse_mode": "HTML"})
        else:
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"Mavjud hududlar: ALL, {', '.join(REGIONS_RAW.keys())}"})
    elif text.startswith("/train_driver "):
        classifier.add_sample(text.removeprefix("/train_driver ").strip(), 0)
        await bot_api("sendMessage", {"chat_id": chat_id, "text": "✅ Haydovchi sifatida AI ga o'rgatildi."})
    elif text.startswith("/train_client "):
        classifier.add_sample(text.removeprefix("/train_client ").strip(), 1)
        await bot_api("sendMessage", {"chat_id": chat_id, "text": "✅ Mijoz sifatida AI ga o'rgatildi."})
    elif text.startswith("/ban "):
        try:
            uid = int(text.split()[1])
            db.add_blacklist(uid)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"🚫 <code>{uid}</code> bloklandi.", "parse_mode": "HTML"})
        except Exception:
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "Foydalanish: /ban 123456789"})
    elif text.startswith("/unban "):
        try:
            uid = int(text.split()[1])
            db.remove_blacklist(uid)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"✅ <code>{uid}</code> blokdan chiqarildi.", "parse_mode": "HTML"})
        except Exception:
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "Foydalanish: /unban 123456789"})
    elif text.startswith("/mute "):
        try:
            gid = int(text.split()[1])
            db.mute_chat(gid)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"🔕 <code>{gid}</code> o'chirildi.", "parse_mode": "HTML"})
        except Exception:
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "Foydalanish: /mute -1001234567890"})
    elif text.startswith("/unmute "):
        try:
            gid = int(text.split()[1])
            db.unmute_chat(gid)
            await bot_api("sendMessage", {"chat_id": chat_id, "text": f"🔔 <code>{gid}</code> qayta yoqildi.", "parse_mode": "HTML"})
        except Exception:
            await bot_api("sendMessage", {"chat_id": chat_id, "text": "Foydalanish: /unmute -1001234567890"})


# ================= 10. FON JARAYONLARI VA ISHGA TUSHIRISH =================
async def bot_polling_loop():
    offset = 0
    await register_bot_commands()
    log.info("Shaxsiy Bot Polling faol!")
    while True:
        try:
            res = await bot_api("getUpdates", {
                "offset": offset,
                "timeout": 25,
                "allowed_updates": ["callback_query", "message"],
            })
            if res.get("ok"):
                for upd in res.get("result", []):
                    offset = upd["update_id"] + 1
                    if "callback_query" in upd:
                        asyncio.create_task(handle_callback(upd["callback_query"]))
                    elif "message" in upd:
                        asyncio.create_task(handle_owner_message(upd["message"]))
            else:
                await asyncio.sleep(3)
        except Exception as e:
            log.error(f"Polling xato: {e}")
            await asyncio.sleep(3)


async def daily_auto_report_loop():
    last_sent_date = ""
    while True:
        now = datetime.now(UZB_TZ)
        today_str = now.strftime("%Y-%m-%d")
        if now.hour == 23 and now.minute == 59 and last_sent_date != today_str:
            last_sent_date = today_str
            await bot_api("sendMessage", {
                "chat_id": OWNER_ID,
                "text": "🌙 <b>KUN YAKUNI — AVTOMATIK HISOBOT</b>\n\n" + render_panel_text("day"),
                "parse_mode": "HTML",
                "reply_markup": get_panel_keyboard("day"),
            })
        await asyncio.sleep(30)


async def main():
    global http_session
    connector = aiohttp.TCPConnector(limit=25, keepalive_timeout=60)
    http_session = aiohttp.ClientSession(connector=connector)

    ai_mode = "Scikit-Learn ML + 4-Til NLP" if SKLEARN_AVAILABLE else "Yengil Python AI + 4-Til NLP"
    voice_status = "FAOL (uz/ru/en + shovqin filtri)" if (recognizer and FFMPEG_AVAILABLE) else "O'CHIQ"
    log.info(f"AI: {ai_mode} | Ovoz/Video-note AI: {voice_status}")

    try:
        await client.start()
        me = await client.get_me()
        log.info(f"Ulandi: {me.first_name} (@{me.username}) — Guruh + Kanal PRO tizim faol!")

        await asyncio.gather(
            client.run_until_disconnected(),
            bot_polling_loop(),
            daily_auto_report_loop(),
        )
    finally:
        await http_session.close()


if __name__ == "__main__":
    asyncio.run(main())