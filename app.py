"""
CivicEye - Crowdsourced Civic Issue Reporting Platform
Final Year BTech Project | Streamlit + SQLite + PyDeck + Folium

Ye ek hi file mein poori website hai.
Run locally:   streamlit run app.py
Admin login:   admin / (password from Streamlit Secrets: ADMIN_PASSWORD)

Sections:
  1. CONFIG    - categories, departments, SLA, zones, points, translations
  2. UTILS     - password hashing, Haversine distance, AI category, priority, SLA, image/GPS
  3. DATABASE  - SQLite tables: users, issues, upvotes, comments, status_history, notifications
  4. UI        - Streamlit pages
"""

import hashlib
import io
import json
import math
import os
import random
import re
import secrets
import sqlite3
import sys
from contextlib import closing
from datetime import datetime, timedelta, timezone

import pandas as pd
import pydeck as pdk
import streamlit as st
from PIL import Image, ImageOps

# Optional: click-on-map location picker (works if folium + streamlit-folium are installed)
try:
    import folium
    from streamlit_folium import st_folium
    HAS_FOLIUM = True
except ImportError:
    HAS_FOLIUM = False



# ############################################################################
# 1. CONFIG
# ############################################################################
APP_NAME = "CivicEye"
TAGLINE = "Report it. Track it. Fix it."

DEFAULT_LOCATION = (28.6139, 77.2090)  # New Delhi (lat, lon)

# category -> department, SLA (days to resolve), icon
CATEGORIES = {
    "Pothole / Road Damage":          {"dept": "Public Works Dept (PWD)",        "sla": 7,  "icon": "🕳️"},
    "Garbage / Sanitation":           {"dept": "Sanitation Dept",                "sla": 2,  "icon": "🗑️"},
    "Streetlight":                    {"dept": "Electricity Dept",               "sla": 3,  "icon": "💡"},
    "Water Leakage / Drainage":       {"dept": "Water & Sewerage Board",         "sla": 3,  "icon": "🚰"},
    "Stray Animals":                  {"dept": "Animal Control Cell",            "sla": 5,  "icon": "🐕"},
    "Illegal Parking / Encroachment": {"dept": "Traffic Police / Enforcement",   "sla": 2,  "icon": "🚗"},
    "Fallen Tree / Park Maintenance": {"dept": "Horticulture Dept",              "sla": 4,  "icon": "🌳"},
    "Open Manhole / Public Hazard":   {"dept": "Public Works Dept (PWD)",        "sla": 1,  "icon": "⚠️"},
    "Rash Driving / Traffic Violation": {"dept": "Traffic Police",               "sla": 1,  "icon": "🚨"},
    "Other":                          {"dept": "General Administration",         "sla": 10, "icon": "📌"},
}

STATUSES = ["Reported", "Acknowledged", "In Progress", "Resolved", "Rejected"]
OPEN_STATUSES = ["Reported", "Acknowledged", "In Progress"]
SEVERITIES = ["Low", "Medium", "High", "Critical"]
SEVERITY_WEIGHT = {"Low": 1, "Medium": 2, "High": 3, "Critical": 4}

STATUS_COLORS = {
    "Reported": "#E53935", "Acknowledged": "#FB8C00", "In Progress": "#F9A825",
    "Resolved": "#43A047", "Rejected": "#757575",
}
STATUS_RGB = {k: [int(v[i:i + 2], 16) for i in (1, 3, 5)] for k, v in STATUS_COLORS.items()}

# Zones/wards: issue gets assigned to the nearest zone centre automatically
ZONES = {
    "Central Zone": (28.6328, 77.2197),
    "North Zone": (28.7041, 77.1025),
    "South Zone": (28.5355, 77.2100),
    "East Zone": (28.6280, 77.2950),
    "West Zone": (28.6519, 77.0900),
    "New Delhi Zone": (28.5900, 77.1900),
}

# Keyword based "AI" auto-categorisation (description padh ke category suggest karta hai)
CATEGORY_KEYWORDS = {
    "Pothole / Road Damage": ["pothole", "road", "crack", "gaddha", "gadda", "sadak", "speed breaker", "footpath"],
    "Garbage / Sanitation": ["garbage", "trash", "waste", "kachra", "kooda", "dustbin", "dump", "smell", "litter", "badbu"],
    "Streetlight": ["light", "streetlight", "lamp", "dark", "bulb", "andhera", "batti"],
    "Water Leakage / Drainage": ["water", "leak", "pipe", "drain", "sewage", "nali", "flood", "waterlogging", "overflow", "paani"],
    "Stray Animals": ["dog", "cow", "stray", "animal", "monkey", "kutta", "bull", "saand", "bandar"],
    "Illegal Parking / Encroachment": ["parking", "encroach", "hawker", "blocked", "vendor", "illegal", "kabza"],
    "Fallen Tree / Park Maintenance": ["tree", "branch", "park", "ped", "garden", "grass", "fallen"],
    "Open Manhole / Public Hazard": ["manhole", "open drain", "live wire", "naked wire", "hazard", "khula", "gutter",
                                     "electric pole", "transformer", "spark"],
    "Rash Driving / Traffic Violation": ["rash", "overspeed", "speeding", "wrong side", "red light", "drunk",
                                         "helmet", "triple riding", "stunt", "racing", "zigzag", "road rage",
                                         "number plate", "vehicle no", "tez", "challan"],
}

# Ye categories ki photo aur vehicle number sirf admin aur reporter ko dikhte hain (privacy)
SENSITIVE_CATEGORIES = {"Rash Driving / Traffic Violation"}
# Ye categories mein "turant khatra" ho sakta hai -> 112 emergency banner dikhega
EMERGENCY_CATEGORIES = {"Open Manhole / Public Hazard", "Rash Driving / Traffic Violation"}
EMERGENCY_NUMBER = "112"  # India's single emergency number (police / fire / ambulance)

# Official government channels jahan complaint aage bheji ja sakti hai.
# (name, url or None, note). Apne shehar ke hisaab se badal sakte ho.
CPGRAMS = ("CPGRAMS - Public Grievance Portal (Govt of India)", "https://pgportal.gov.in/",
           "Login karke 'Lodge Public Grievance' mein neeche diya complaint text paste karo.")
AUTHORITY_CHANNELS = {
    "Rash Driving / Traffic Violation": [
        ("Delhi Traffic Police - Traffic Prahari", "https://traffic.delhipolice.gov.in/",
         "Traffic Prahari app mein photo/video ke saath violation report karo."),
        ("Emergency: dial 112", None, "Accident ya turant khatra ho to 112 pe call karo."),
        CPGRAMS,
    ],
    "Open Manhole / Public Hazard": [
        ("Emergency: dial 112", None, "Kisi ki jaan ko khatra ho to turant 112 pe call karo."),
        ("MCD 311 app (Delhi)", None, "Play Store / App Store se 'MCD 311' app mein photo ke saath complaint karo."),
        CPGRAMS,
    ],
    "_default": [
        ("MCD 311 app (Delhi)", None, "Play Store / App Store se 'MCD 311' app mein photo ke saath complaint karo."),
        CPGRAMS,
    ],
}

# Urgency detection: ye words description mein ho to severity badhane ka suggestion
URGENT_KEYWORDS = ["accident", "injur", "danger", "khatra", "child", "bachche", "school", "hospital", "electric",
                   "current", "shock", "fire", "aag", "collapse", "death", "open manhole", "live wire", "emergency",
                   "rash", "drunk", "overspeed", "wrong side", "stunt"]

# Gamification
POINTS = {"report": 10, "comment": 2, "upvote_given": 1, "issue_resolved": 20}
BADGES = [  # (min points, badge)
    (0, "🌱 Newcomer"),
    (30, "🔍 Spotter"),
    (100, "🦸 Civic Hero"),
    (250, "🏆 City Champion"),
]

MAX_REPORTS_PER_HOUR = 5        # spam prevention
DUPLICATE_RADIUS_M = 150         # same category issue within this distance = possible duplicate
MAX_IMAGE_MB = 8
OTP_VALID_MIN = 10              # OTP 10 minute tak valid
OTP_RESEND_SEC = 60             # dobara OTP 60 second baad
OTP_MAX_ATTEMPTS = 5
LIVE_REFRESH_SEC = 10           # real-time refresh interval

# --------------------------------------------------------------------------
# Translations (English / Hindi)
# --------------------------------------------------------------------------
T = {
    "en": {
        "home": "🏠 Home", "report": "📢 Report Issue", "map": "🗺️ Explore Map", "issues": "📋 All Issues",
        "track": "🔎 Track Issue", "analytics": "📊 Analytics", "profile": "👤 My Profile",
        "leaderboard": "🏆 Leaderboard", "admin": "🛠️ Admin Panel", "about": "ℹ️ About",
        "contact": "📞 Contact & Feedback", "privacy": "🍪 Privacy & Cookies", "faq": "❓ Help & FAQ",
        "login": "Login", "signup": "Sign up", "logout": "Logout", "username": "Username",
        "password": "Password", "full_name": "Full name", "welcome": "Welcome",
        "need_login": "Please login from the sidebar to use this feature.",
        "hero": "Potholes, garbage, broken streetlights, water leakage — report problems in your area with a photo "
                "and location. Upvote issues that affect you and track them till they are fixed.",
    },
    "hi": {
        "home": "🏠 होम", "report": "📢 शिकायत दर्ज करें", "map": "🗺️ नक्शा देखें", "issues": "📋 सभी शिकायतें",
        "track": "🔎 शिकायत ट्रैक करें", "analytics": "📊 विश्लेषण", "profile": "👤 मेरी प्रोफ़ाइल",
        "leaderboard": "🏆 लीडरबोर्ड", "admin": "🛠️ एडमिन पैनल", "about": "ℹ️ जानकारी",
        "contact": "📞 संपर्क और फीडबैक", "privacy": "🍪 प्राइवेसी और कुकीज़", "faq": "❓ मदद और सवाल",
        "login": "लॉगिन", "signup": "साइन अप", "logout": "लॉगआउट", "username": "यूज़रनेम",
        "password": "पासवर्ड", "full_name": "पूरा नाम", "welcome": "स्वागत है",
        "need_login": "इस सुविधा के लिए साइडबार से लॉगिन करें।",
        "hero": "गड्ढे, कचरा, खराब स्ट्रीटलाइट, पानी का रिसाव — फोटो और लोकेशन के साथ अपने इलाके की समस्या दर्ज करें। "
                "जो समस्याएँ आपको भी परेशान करती हैं उन्हें अपवोट करें और हल होने तक ट्रैक करें।",
    },
}

# ############################################################################
# 2. UTILS
# ############################################################################
DT_FMT = "%Y-%m-%d %H:%M:%S"
IST = timedelta(hours=5, minutes=30)  # server/browser may run in UTC, so always show Indian time


def now() -> datetime:
    return (datetime.now(timezone.utc) + IST).replace(tzinfo=None)


def now_str() -> str:
    return now().strftime(DT_FMT)


def parse_dt(s):
    if not isinstance(s, str) or not s:
        return None
    try:
        return datetime.strptime(s, DT_FMT)
    except ValueError:
        return None


# ----------------------------------------------------------------------------
# Security: password hashing with PBKDF2 + random salt (passwords never stored in plain text)
# ----------------------------------------------------------------------------
def hash_password(password: str, salt: str = None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), salt.encode(), 100_000).hex()
    return digest, salt


def verify_password(password: str, digest: str, salt: str) -> bool:
    return secrets.compare_digest(hash_password(password, salt)[0], digest)


# ----------------------------------------------------------------------------
# Geo
# ----------------------------------------------------------------------------
def haversine_m(lat1, lon1, lat2, lon2) -> float:
    """Distance in metres between two lat/lon points."""
    r = 6_371_000
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = math.radians(lat2 - lat1), math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def nearest_zone(lat, lon) -> str:
    return min(ZONES, key=lambda z: haversine_m(lat, lon, *ZONES[z]))


# ----------------------------------------------------------------------------
# Smart text analysis
# ----------------------------------------------------------------------------
def suggest_category(text: str):
    """Returns (category, confidence 0-1) based on keyword matches."""
    text = (text or "").lower()
    scores = {cat: sum(kw in text for kw in kws) for cat, kws in CATEGORY_KEYWORDS.items()}
    total = sum(scores.values())
    best = max(scores, key=scores.get)
    if scores[best] == 0:
        return "Other", 0.0
    return best, round(scores[best] / total, 2)


def detect_urgency(text: str):
    text = (text or "").lower()
    return [kw for kw in URGENT_KEYWORDS if kw in text]


def priority_score(severity, upvotes, created_at, text="") -> int:
    """Higher = fix first. Severity + public support + age + urgent words."""
    created = parse_dt(created_at) or now()
    age_days = max((now() - created).days, 0)
    score = SEVERITY_WEIGHT.get(severity, 2) * 10 + (upvotes or 0) * 3 + min(age_days, 30)
    if detect_urgency(text):
        score += 15
    return int(score)


def priority_label(score: int) -> str:
    if score >= 60:
        return "🔴 P1 - Urgent"
    if score >= 40:
        return "🟠 P2 - High"
    if score >= 25:
        return "🟡 P3 - Normal"
    return "🟢 P4 - Low"


def sla_info(category, status, created_at, resolved_at=None):
    """Returns (sla_days, days_taken_or_open, is_overdue)."""
    sla = CATEGORIES.get(category, CATEGORIES["Other"])["sla"]
    start = parse_dt(created_at) or now()
    end = parse_dt(resolved_at) or now()
    days = round((end - start).total_seconds() / 86400, 1)
    overdue = status not in ("Resolved", "Rejected") and days > sla
    return sla, days, overdue


def badge_for(points: int) -> str:
    badge = BADGES[0][1]
    for threshold, name in BADGES:
        if points >= threshold:
            badge = name
    return badge


def next_badge(points: int):
    for threshold, name in BADGES:
        if points < threshold:
            return name, threshold
    return None, None


# ----------------------------------------------------------------------------
# Images
# ----------------------------------------------------------------------------
def _to_float(x):
    try:
        return float(x)
    except TypeError:
        return x[0] / x[1]


def extract_gps(image_bytes: bytes):
    """Reads GPS location from photo EXIF (if the phone saved it). Returns (lat, lon) or None."""
    try:
        img = Image.open(io.BytesIO(image_bytes))
        gps = img.getexif().get_ifd(0x8825)
        if not gps or 2 not in gps or 4 not in gps:
            return None
        lat = sum(_to_float(v) / d for v, d in zip(gps[2], (1, 60, 3600)))
        lon = sum(_to_float(v) / d for v, d in zip(gps[4], (1, 60, 3600)))
        if gps.get(1) == "S":
            lat = -lat
        if gps.get(3) == "W":
            lon = -lon
        return round(lat, 6), round(lon, 6)
    except Exception:
        return None


def compress_image(image_bytes: bytes, max_side=1280, quality=72) -> bytes:
    """Resize + JPEG compress so the database stays small. Also fixes phone rotation."""
    img = Image.open(io.BytesIO(image_bytes))
    img = ImageOps.exif_transpose(img).convert("RGB")
    img.thumbnail((max_side, max_side))
    out = io.BytesIO()
    img.save(out, format="JPEG", quality=quality, optimize=True)
    return out.getvalue()


# ----------------------------------------------------------------------------
# Secrets (Streamlit Cloud -> App settings -> Secrets)
# ----------------------------------------------------------------------------
def get_secret(key, default=None):
    try:
        return st.secrets[key]
    except Exception:
        return default


def email_configured() -> bool:
    return bool(get_secret("SMTP_EMAIL") and get_secret("SMTP_PASSWORD"))


def sms_configured() -> bool:
    return bool(get_secret("TWILIO_SID") and get_secret("TWILIO_TOKEN") and get_secret("TWILIO_FROM"))


# ----------------------------------------------------------------------------
# Email + SMS sending
# ----------------------------------------------------------------------------
def send_email(to, subject, body, attachment=None, attachment_name="photo.jpg"):
    """Sends an email through SMTP (Gmail by default). Returns (ok, message)."""
    if not email_configured():
        return False, "email service not configured"
    import smtplib
    from email.message import EmailMessage
    try:
        msg = EmailMessage()
        msg["From"] = f"{APP_NAME} <{get_secret('SMTP_EMAIL')}>"
        msg["To"] = to
        msg["Subject"] = subject
        msg.set_content(body)
        if attachment:
            msg.add_attachment(attachment, maintype="image", subtype="jpeg", filename=attachment_name)
        host = get_secret("SMTP_HOST", "smtp.gmail.com")
        port = int(get_secret("SMTP_PORT", 465))
        with smtplib.SMTP_SSL(host, port, timeout=20) as server:
            server.login(get_secret("SMTP_EMAIL"), get_secret("SMTP_PASSWORD"))
            server.send_message(msg)
        return True, "sent"
    except Exception as e:  # never crash the app because of email
        return False, f"email failed: {type(e).__name__}"


def send_sms(phone, body):
    """Sends an SMS through Twilio (optional, paid service). Returns (ok, message)."""
    if not sms_configured():
        return False, "SMS service not configured"
    import base64
    import urllib.parse
    import urllib.request
    try:
        sid = get_secret("TWILIO_SID")
        url = f"https://api.twilio.com/2010-04-01/Accounts/{sid}/Messages.json"
        data = urllib.parse.urlencode({"To": phone, "From": get_secret("TWILIO_FROM"), "Body": body}).encode()
        req = urllib.request.Request(url, data=data)
        token = base64.b64encode(f"{sid}:{get_secret('TWILIO_TOKEN')}".encode()).decode()
        req.add_header("Authorization", f"Basic {token}")
        with urllib.request.urlopen(req, timeout=20) as r:
            return (200 <= r.status < 300), "sent"
    except Exception as e:
        return False, f"SMS failed: {type(e).__name__}"


# ----------------------------------------------------------------------------
# OTP, validation, tracking ID, complaint letter
# ----------------------------------------------------------------------------
def generate_otp() -> str:
    return f"{secrets.randbelow(1_000_000):06d}"


def hash_otp(code: str, user_id) -> str:
    return hashlib.sha256(f"{user_id}:{code}".encode()).hexdigest()


def valid_email(email: str) -> bool:
    return bool(re.fullmatch(r"[^@\s]+@[^@\s]+\.[A-Za-z]{2,}", (email or "").strip()))


def normalize_phone(phone: str):
    """Indian mobile number -> +91XXXXXXXXXX, or None if invalid."""
    digits = re.sub(r"\D", "", phone or "")
    if len(digits) == 12 and digits.startswith("91"):
        digits = digits[2:]
    if len(digits) == 11 and digits.startswith("0"):
        digits = digits[1:]
    if len(digits) == 10 and digits[0] in "6789":
        return "+91" + digits
    return None


def mask_contact(value: str) -> str:
    if not value:
        return ""
    if "@" in value:
        name, domain = value.split("@", 1)
        return name[:2] + "***@" + domain
    return value[:3] + "******" + value[-2:]


def make_tracking_id(issue_id: int, created_at: str) -> str:
    """Human friendly unique complaint number, e.g. CE-261201-0019."""
    d = parse_dt(created_at) or now()
    return f"CE-{d:%y%m%d}-{int(issue_id):04d}"


def complaint_text(issue: dict) -> str:
    """Formal complaint letter that can be pasted on a government portal."""
    vehicle = f"\nVehicle number: {issue['vehicle_number']}" if issue.get("vehicle_number") else ""
    return (
        f"Subject: {issue['category']} - {issue['title']} (Ref: {issue['tracking_id']})\n\n"
        f"Respected Sir/Madam,\n\n"
        f"I wish to report the following civic issue for urgent action:\n\n"
        f"Issue: {issue['title']}\n"
        f"Category: {issue['category']}\n"
        f"Severity: {issue['severity']}\n"
        f"Location: {issue['address']} (GPS: {issue['latitude']:.6f}, {issue['longitude']:.6f})\n"
        f"Google Maps: https://maps.google.com/?q={issue['latitude']:.6f},{issue['longitude']:.6f}\n"
        f"Reported on: {str(issue['created_at'])[:16]}{vehicle}\n\n"
        f"Details: {issue['description']}\n\n"
        f"Concerned department: {issue['department']}\n"
        f"Reference number on {APP_NAME}: {issue['tracking_id']}\n\n"
        f"Kindly take necessary action at the earliest.\n\nThank you."
    )


# ############################################################################
# 3. DATABASE
# ############################################################################
# On Streamlit Cloud / local: civiceye.db file. In the browser version (stlite / GitHub Pages) the
# database lives in /mnt, which is saved in the browser's IndexedDB so data survives a page refresh.
if os.environ.get("CIVICEYE_DB"):
    DB_PATH = os.environ["CIVICEYE_DB"]
elif sys.platform == "emscripten" and os.path.isdir("/mnt"):
    DB_PATH = "/mnt/civiceye.db"
else:
    DB_PATH = "civiceye.db"


# ----------------------------------------------------------------------------
# Low level helpers
# ----------------------------------------------------------------------------
def _connect():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    return conn


def _exec(sql, params=()):
    with closing(_connect()) as conn, conn:
        cur = conn.execute(sql, params)
        return cur.lastrowid


def _one(sql, params=()):
    with closing(_connect()) as conn:
        return conn.execute(sql, params).fetchone()


def _df(sql, params=()):
    with closing(_connect()) as conn:
        df = pd.read_sql_query(sql, conn, params=params)
    # New pandas versions turn empty text into NaN (which prints as "nan"). Keep it as None instead.
    for c in df.columns:
        if not pd.api.types.is_numeric_dtype(df[c]):
            df[c] = df[c].astype(object).where(df[c].notna(), None)
    return df


# ----------------------------------------------------------------------------
# Schema + seed
# ----------------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT UNIQUE NOT NULL,
    full_name TEXT,
    password_hash TEXT NOT NULL,
    salt TEXT NOT NULL,
    role TEXT DEFAULT 'citizen',          -- citizen | admin
    points INTEGER DEFAULT 0,
    created_at TEXT,
    email TEXT,
    phone TEXT,
    is_verified INTEGER DEFAULT 1,        -- new signups start at 0 until OTP is verified
    verify_via TEXT,                      -- email | sms
    otp_hash TEXT,
    otp_expires TEXT,
    otp_sent_at TEXT,
    otp_attempts INTEGER DEFAULT 0,
    is_blocked INTEGER DEFAULT 0,         -- admin can block a user
    last_login TEXT,
    failed_logins INTEGER DEFAULT 0,
    locked_until TEXT                     -- temporary lock after too many wrong passwords
);
CREATE TABLE IF NOT EXISTS issues (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    title TEXT NOT NULL,
    description TEXT,
    category TEXT,
    severity TEXT,
    department TEXT,
    zone TEXT,
    latitude REAL,
    longitude REAL,
    address TEXT,
    image BLOB,
    resolution_image BLOB,
    reporter_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    is_anonymous INTEGER DEFAULT 0,
    status TEXT DEFAULT 'Reported',
    upvotes INTEGER DEFAULT 0,
    admin_note TEXT,
    rating INTEGER,
    feedback TEXT,
    created_at TEXT,
    updated_at TEXT,
    resolved_at TEXT,
    tracking_id TEXT,
    vehicle_number TEXT
);
CREATE TABLE IF NOT EXISTS upvotes (
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT,
    PRIMARY KEY (issue_id, user_id)
);
CREATE TABLE IF NOT EXISTS comments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    user_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    text TEXT,
    created_at TEXT
);
CREATE TABLE IF NOT EXISTS status_history (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    status TEXT,
    note TEXT,
    changed_by TEXT,
    changed_at TEXT
);
CREATE TABLE IF NOT EXISTS notifications (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
    message TEXT,
    is_read INTEGER DEFAULT 0,
    created_at TEXT
);
CREATE TABLE IF NOT EXISTS site_feedback (           -- "Contact us / Feedback" form
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    name TEXT,
    email TEXT,
    kind TEXT,
    rating INTEGER,
    message TEXT,
    status TEXT DEFAULT 'New',
    created_at TEXT
);
CREATE TABLE IF NOT EXISTS settings (                -- site-wide settings controlled by admin
    key TEXT PRIMARY KEY,
    value TEXT
);
CREATE TABLE IF NOT EXISTS forwards (                -- complaint forwarded to authority log
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    channel TEXT,
    recipient TEXT,
    status TEXT,                                     -- sent | failed | ready | simulated
    detail TEXT,
    created_at TEXT
);
"""

# Columns added in later versions. Old databases get them automatically (no data loss).
MIGRATIONS = {
    "users": {"email": "TEXT", "phone": "TEXT", "is_verified": "INTEGER DEFAULT 1", "verify_via": "TEXT",
              "otp_hash": "TEXT", "otp_expires": "TEXT", "otp_sent_at": "TEXT", "otp_attempts": "INTEGER DEFAULT 0",
              "is_blocked": "INTEGER DEFAULT 0", "last_login": "TEXT", "failed_logins": "INTEGER DEFAULT 0",
              "locked_until": "TEXT"},
    "issues": {"tracking_id": "TEXT", "vehicle_number": "TEXT"},
}


def migrate():
    with closing(_connect()) as conn, conn:
        for table, cols in MIGRATIONS.items():
            have = {r["name"] for r in conn.execute(f"PRAGMA table_info({table})")}
            for col, typ in cols.items():
                if col not in have:
                    conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {typ}")


def backfill_tracking_ids():
    with closing(_connect()) as conn, conn:
        for r in conn.execute("SELECT id, created_at FROM issues WHERE tracking_id IS NULL").fetchall():
            conn.execute("UPDATE issues SET tracking_id=? WHERE id=?", (make_tracking_id(r["id"], r["created_at"]), r["id"]))
        conn.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_issues_tracking ON issues(tracking_id)")


def init_db(admin_password: str):
    with closing(_connect()) as conn, conn:
        conn.executescript(SCHEMA)
    migrate()
    admin = _one("SELECT * FROM users WHERE username='admin'")
    if not admin:
        create_user("admin", "Municipal Admin", admin_password, role="admin")
    elif not verify_password(admin_password, admin["password_hash"], admin["salt"]):
        # Secrets mein password badla -> admin ka password bhi update ho jaye
        digest, salt = hash_password(admin_password)
        _exec("UPDATE users SET password_hash=?, salt=?, is_verified=1 WHERE id=?", (digest, salt, admin["id"]))
    remove_fake_data()
    backfill_tracking_ids()


def remove_fake_data():
    """Earlier versions created a public 'demo' account with sample (fake) complaints. Delete them once."""
    # only the auto-created demo account (it had no email); a real user who signs up as 'demo' is never touched
    demo = _one("SELECT id FROM users WHERE username='demo' AND email IS NULL AND full_name='Demo Citizen'")
    if demo:
        with closing(_connect()) as conn, conn:
            conn.execute("DELETE FROM issues WHERE reporter_id=?", (demo["id"],))
            conn.execute("DELETE FROM users WHERE id=?", (demo["id"],))


def get_setting(key, default=""):
    row = _one("SELECT value FROM settings WHERE key=?", (key,))
    return row["value"] if row else default


def set_setting(key, value):
    _exec("INSERT INTO settings (key, value) VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
          (key, str(value)))


def setting_on(key, default=True) -> bool:
    return get_setting(key, "1" if default else "0") == "1"


def add_feedback(user_id, name, email, kind, rating, message):
    return _exec("""INSERT INTO site_feedback (user_id, name, email, kind, rating, message, created_at)
                    VALUES (?,?,?,?,?,?,?)""", (user_id, name, email, kind, rating, message, now_str()))


def feedback_df():
    return _df("SELECT id, created_at, name, email, kind, rating, message, status FROM site_feedback ORDER BY id DESC")


def set_feedback_status(fid, status):
    _exec("UPDATE site_feedback SET status=? WHERE id=?", (status, fid))


def recent_feedback_count(user_id, minutes=10):
    since = (now() - timedelta(minutes=minutes)).strftime(DT_FMT)
    return _one("SELECT COUNT(*) AS c FROM site_feedback WHERE user_id IS ? AND created_at>=?", (user_id, since))["c"]


# ----------------------------------------------------------------------------
# Users
# ----------------------------------------------------------------------------
def create_user(username, full_name, password, role="citizen", email=None, phone=None, verified=True,
                verify_via=None):
    username = username.strip().lower()
    if _one("SELECT id FROM users WHERE username=?", (username,)):
        return None
    digest, salt = hash_password(password)
    return _exec("""INSERT INTO users (username, full_name, password_hash, salt, role, created_at, email, phone,
                    is_verified, verify_via) VALUES (?,?,?,?,?,?,?,?,?,?)""",
                 (username, full_name, digest, salt, role, now_str(), (email or "").strip().lower() or None,
                  phone, int(verified), verify_via))


def email_taken(email):
    return bool(_one("SELECT 1 FROM users WHERE lower(email)=?", ((email or "").strip().lower(),)))


def phone_taken(phone):
    return bool(_one("SELECT 1 FROM users WHERE phone=?", (phone,)))


def authenticate(username, password):
    """Login with username OR email."""
    key = username.strip().lower()
    row = _one("SELECT * FROM users WHERE username=? OR lower(email)=?", (key, key))
    if row and verify_password(password, row["password_hash"], row["salt"]):
        return dict(row)
    return None


def get_user(user_id):
    row = _one("""SELECT id, username, full_name, role, points, created_at, email, phone, is_verified, verify_via,
                  otp_sent_at, is_blocked, last_login FROM users WHERE id=?""", (user_id,))
    return dict(row) if row else None


def find_user(username_or_email):
    key = (username_or_email or "").strip().lower()
    row = _one("SELECT id FROM users WHERE username=? OR lower(email)=?", (key, key))
    return get_user(row["id"]) if row else None


MAX_LOGIN_FAILS, LOCK_MINUTES = 5, 10


def login_lock_minutes(username_or_email) -> int:
    """Minutes left on a temporary lock (0 if not locked)."""
    u = find_user(username_or_email)
    if not u:
        return 0
    row = _one("SELECT locked_until FROM users WHERE id=?", (u["id"],))
    until = parse_dt(row["locked_until"]) if row else None
    if until and until > now():
        return max(1, int((until - now()).total_seconds() // 60) + 1)
    return 0


def record_login(username_or_email, success: bool):
    u = find_user(username_or_email)
    if not u:
        return
    if success:
        _exec("UPDATE users SET last_login=?, failed_logins=0, locked_until=NULL WHERE id=?", (now_str(), u["id"]))
        return
    _exec("UPDATE users SET failed_logins = COALESCE(failed_logins, 0) + 1 WHERE id=?", (u["id"],))
    fails = _one("SELECT failed_logins FROM users WHERE id=?", (u["id"],))["failed_logins"]
    if fails >= MAX_LOGIN_FAILS:
        until = (now() + timedelta(minutes=LOCK_MINUTES)).strftime(DT_FMT)
        _exec("UPDATE users SET locked_until=?, failed_logins=0 WHERE id=?", (until, u["id"]))


def update_profile(user_id, full_name, phone):
    _exec("UPDATE users SET full_name=?, phone=? WHERE id=?", (full_name, phone, user_id))


def set_password(user_id, new_password):
    digest, salt = hash_password(new_password)
    _exec("UPDATE users SET password_hash=?, salt=?, otp_hash=NULL, otp_attempts=0 WHERE id=?", (digest, salt, user_id))


def set_blocked(user_id, blocked: bool):
    _exec("UPDATE users SET is_blocked=? WHERE id=?", (int(blocked), user_id))


def delete_user(user_id):
    _exec("DELETE FROM users WHERE id=?", (user_id,))


def issue_otp(user_id, purpose="verify"):
    """Creates a new OTP, sends it by email/SMS. Returns (sent_ok, message, code_if_demo)."""
    u = get_user(user_id)
    code = generate_otp()
    expires = (now() + timedelta(minutes=OTP_VALID_MIN)).strftime(DT_FMT)
    _exec("UPDATE users SET otp_hash=?, otp_expires=?, otp_sent_at=?, otp_attempts=0 WHERE id=?",
          (hash_otp(code, user_id), expires, now_str(), user_id))
    what = "password reset" if purpose == "reset" else "verification"
    text = (f"Your {APP_NAME} {what} code is {code}. It is valid for {OTP_VALID_MIN} minutes. "
            f"Do not share it with anyone.")
    if u["verify_via"] == "sms":
        ok, msg = send_sms(u["phone"], text)
        where = mask_contact(u["phone"])
    else:
        ok, msg = send_email(u["email"], f"{APP_NAME} {what} code: {code}",
                             f"Hello {u['full_name']},\n\n{text}\n\n- Team {APP_NAME}")
        where = mask_contact(u["email"])
    if ok:
        return True, f"OTP sent to {where}", None
    return False, f"Demo mode ({msg})", code   # service not set up -> show code on screen


def otp_wait_seconds(user_id) -> int:
    u = get_user(user_id)
    sent = parse_dt(u.get("otp_sent_at")) if u else None
    if not sent:
        return 0
    return max(0, OTP_RESEND_SEC - int((now() - sent).total_seconds()))


def check_otp(user_id, code, mark_verified=True):
    row = _one("SELECT otp_hash, otp_expires, otp_attempts FROM users WHERE id=?", (user_id,))
    if not row or not row["otp_hash"]:
        return False, "No OTP found. Please click 'Resend OTP'."
    if (row["otp_attempts"] or 0) >= OTP_MAX_ATTEMPTS:
        return False, "Too many wrong attempts. Please click 'Resend OTP'."
    exp = parse_dt(row["otp_expires"])
    if not exp or now() > exp:
        return False, "OTP expired. Please click 'Resend OTP'."
    if not secrets.compare_digest(hash_otp(code.strip(), user_id), row["otp_hash"]):
        _exec("UPDATE users SET otp_attempts = otp_attempts + 1 WHERE id=?", (user_id,))
        left = OTP_MAX_ATTEMPTS - (row["otp_attempts"] or 0) - 1
        return False, f"Wrong OTP. {left} attempt(s) left."
    if mark_verified:
        _exec("UPDATE users SET is_verified=1, otp_hash=NULL, otp_attempts=0 WHERE id=?", (user_id,))
    return True, "Verified"


def add_points(user_id, pts):
    if user_id:
        _exec("UPDATE users SET points = points + ? WHERE id=?", (pts, user_id))


def users_df():
    return _df("""SELECT u.id, u.username, u.full_name, u.email, u.phone, u.is_verified, u.is_blocked, u.role, u.points, u.created_at, u.last_login,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id) AS reports
                  FROM users u ORDER BY u.id""")


def set_role(user_id, role):
    _exec("UPDATE users SET role=? WHERE id=?", (role, user_id))


def leaderboard_df(limit=10):
    return _df("""SELECT u.full_name AS name, u.username, u.points,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id) AS reports,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id AND i.status='Resolved') AS resolved
                  FROM users u WHERE u.role='citizen' ORDER BY u.points DESC LIMIT ?""", (limit,))


# ----------------------------------------------------------------------------
# Issues
# ----------------------------------------------------------------------------
def add_issue(d: dict):
    ts = now_str()
    iid = _exec("""INSERT INTO issues (title, description, category, severity, department, zone, latitude, longitude,
                   address, image, reporter_id, is_anonymous, status, created_at, updated_at, vehicle_number)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?, 'Reported', ?, ?, ?)""",
                (d["title"], d["description"], d["category"], d["severity"], CATEGORIES[d["category"]]["dept"],
                 nearest_zone(d["latitude"], d["longitude"]), d["latitude"], d["longitude"], d["address"],
                 d.get("image"), d["reporter_id"], int(d.get("is_anonymous", False)), ts, ts,
                 (d.get("vehicle_number") or "").strip().upper() or None))
    tid = make_tracking_id(iid, ts)
    _exec("UPDATE issues SET tracking_id=? WHERE id=?", (tid, iid))
    _exec("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
          (iid, "Reported", "Issue reported by citizen", d.get("reporter_username", "citizen"), ts))
    add_points(d["reporter_id"], POINTS["report"])
    notify(d["reporter_id"], f"✅ Your complaint {tid} '{d['title']}' was registered. "
                             f"You earned {POINTS['report']} points!")
    return iid


def get_issue_by_tracking(text):
    """Accepts 'CE-261201-0019', 'ce2612010019', '#19' or '19'."""
    q = (text or "").strip().upper().lstrip("#")
    if not q:
        return None
    if q.isdigit():
        return get_issue(int(q))
    row = _one("SELECT id FROM issues WHERE replace(upper(tracking_id), '-', '')=?", (q.replace("-", ""),))
    return get_issue(row["id"]) if row else None


# ----------------------------------------------------------------------------
# Auto-forward complaint to the authority
# ----------------------------------------------------------------------------
def channels_for(category):
    return AUTHORITY_CHANNELS.get(category, AUTHORITY_CHANNELS["_default"])


def forward_to_authority(issue_id, by="system"):
    """Emails the complaint (with photo) to the authority + logs ready-to-file government portal links.
    Returns list of (channel, status, detail)."""
    issue = get_issue(issue_id)
    if not issue:
        return []
    results = []
    authority_email = get_secret("AUTHORITY_EMAIL")
    body = complaint_text(issue) + f"\n\n(Sent automatically by {APP_NAME} on behalf of the citizen.)"
    subject = f"[{issue['tracking_id']}] {issue['category']}: {issue['title']}"
    if authority_email:
        ok, msg = send_email(authority_email, subject, body, get_image(issue_id))
        results.append((f"Email to {issue['department']}", "sent" if ok else "failed",
                        f"{authority_email} - {msg}"))
    else:
        results.append((f"Email to {issue['department']}", "simulated",
                        "AUTHORITY_EMAIL not set in Secrets - demo mode, no real email sent"))
    for name, url, note in channels_for(issue["category"]):
        results.append((name, "ready", url or note))
    ts = now_str()
    for ch, stt, det in results:
        _exec("INSERT INTO forwards (issue_id, channel, recipient, status, detail, created_at) VALUES (?,?,?,?,?,?)",
              (issue_id, ch, by, stt, det, ts))
    if any(r[1] == "sent" for r in results):
        _exec("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
              (issue_id, issue["status"], f"Complaint emailed to {issue['department']}", "system", ts))
    return results


def forwards_df(issue_id):
    return _df("SELECT channel, status, detail, created_at FROM forwards WHERE issue_id=? ORDER BY id DESC",
               (issue_id,))


def notify_reporter_external(issue, message):
    """Best-effort email/SMS to the reporter (only if they verified that contact)."""
    if not issue.get("reporter_id"):
        return
    u = get_user(issue["reporter_id"])
    if not u or not u.get("is_verified"):
        return
    if u.get("email") and email_configured():
        send_email(u["email"], f"[{issue['tracking_id']}] Update on your complaint", message)
    if u.get("phone") and u.get("verify_via") == "sms" and sms_configured():
        send_sms(u["phone"], message[:300])


ISSUE_COLS = """i.id, i.title, i.description, i.category, i.severity, i.department, i.zone, i.latitude, i.longitude,
    i.address, i.reporter_id, i.is_anonymous, i.status, i.upvotes, i.admin_note, i.rating, i.feedback,
    i.created_at, i.updated_at, i.resolved_at, i.tracking_id, i.vehicle_number,
    (i.image IS NOT NULL) AS has_image, (i.resolution_image IS NOT NULL) AS has_resolution_image,
    CASE WHEN i.is_anonymous=1 THEN 'Anonymous' ELSE COALESCE(u.full_name, 'Unknown') END AS reporter_name,
    (SELECT COUNT(*) FROM comments c WHERE c.issue_id=i.id) AS comment_count"""


def issues_df():
    return _df(f"SELECT {ISSUE_COLS} FROM issues i LEFT JOIN users u ON u.id=i.reporter_id ORDER BY i.id DESC")


def get_issue(issue_id):
    row = _one(f"SELECT {ISSUE_COLS} FROM issues i LEFT JOIN users u ON u.id=i.reporter_id WHERE i.id=?", (issue_id,))
    return dict(row) if row else None


def get_image(issue_id, kind="image"):
    col = "resolution_image" if kind == "resolution" else "image"
    row = _one(f"SELECT {col} AS img FROM issues WHERE id=?", (issue_id,))
    return row["img"] if row else None


def recent_report_count(user_id, hours=1):
    since = (now() - timedelta(hours=hours)).strftime(DT_FMT)
    return _one("SELECT COUNT(*) AS c FROM issues WHERE reporter_id=? AND created_at>=?", (user_id, since))["c"]


def find_nearby(lat, lon, radius_m, category=None, open_only=True):
    df = issues_df()
    if df.empty:
        return df
    if category:
        df = df[df["category"] == category]
    if open_only:
        df = df[df["status"].isin(["Reported", "Acknowledged", "In Progress"])]
    if df.empty:
        return df
    df = df.copy()
    df["distance_m"] = df.apply(lambda r: haversine_m(lat, lon, r["latitude"], r["longitude"]), axis=1).round(0)
    return df[df["distance_m"] <= radius_m].sort_values("distance_m")


def update_issue(issue_id, status, note, admin_username, department=None, severity=None, resolution_image=None):
    issue = get_issue(issue_id)
    if not issue:
        return
    ts = now_str()
    resolved_at = ts if status == "Resolved" and issue["status"] != "Resolved" else issue["resolved_at"]
    if status != "Resolved":
        resolved_at = None
    _exec("""UPDATE issues SET status=?, admin_note=?, updated_at=?, resolved_at=?,
             department=COALESCE(?, department), severity=COALESCE(?, severity) WHERE id=?""",
          (status, note, ts, resolved_at, department, severity, issue_id))
    if resolution_image:
        _exec("UPDATE issues SET resolution_image=? WHERE id=?", (resolution_image, issue_id))
    if status != issue["status"] or note != issue["admin_note"]:
        _exec("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
              (issue_id, status, note, admin_username, ts))
        msg = f"🔔 Complaint {issue['tracking_id']} '{issue['title']}' is now **{status}**." + (f" Note: {note}" if note else "")
        notify(issue["reporter_id"], msg)
        notify_reporter_external(issue, msg.replace("**", "") + f"\nTrack it on {APP_NAME} with ID {issue['tracking_id']}.")
        for row in _df("SELECT user_id FROM upvotes WHERE issue_id=?", (issue_id,)).itertuples():
            if row.user_id != issue["reporter_id"]:
                notify(row.user_id, f"🔔 A complaint you supported ({issue['tracking_id']}) is now {status}.")
    if status == "Resolved" and issue["status"] != "Resolved":
        add_points(issue["reporter_id"], POINTS["issue_resolved"])


def bulk_update(issue_ids, status, note, admin_username):
    for iid in issue_ids:
        update_issue(int(iid), status, note, admin_username)


def delete_issue(issue_id):
    _exec("DELETE FROM issues WHERE id=?", (issue_id,))


def rate_issue(issue_id, rating, feedback):
    _exec("UPDATE issues SET rating=?, feedback=? WHERE id=?", (rating, feedback, issue_id))


def history_df(issue_id):
    return _df("SELECT status, note, changed_by, changed_at FROM status_history WHERE issue_id=? ORDER BY id",
               (issue_id,))


# ----------------------------------------------------------------------------
# Upvotes & comments
# ----------------------------------------------------------------------------
def upvote(issue_id, user_id):
    """Returns True if the upvote was added, False if the user had already upvoted."""
    if _one("SELECT 1 FROM upvotes WHERE issue_id=? AND user_id=?", (issue_id, user_id)):
        return False
    _exec("INSERT INTO upvotes (issue_id, user_id, created_at) VALUES (?,?,?)", (issue_id, user_id, now_str()))
    _exec("UPDATE issues SET upvotes = upvotes + 1 WHERE id=?", (issue_id,))
    add_points(user_id, POINTS["upvote_given"])
    return True


def user_upvotes(user_id):
    if not user_id:
        return set()
    return set(_df("SELECT issue_id FROM upvotes WHERE user_id=?", (user_id,))["issue_id"].tolist())


def add_comment(issue_id, user_id, text):
    _exec("INSERT INTO comments (issue_id, user_id, text, created_at) VALUES (?,?,?,?)",
          (issue_id, user_id, text, now_str()))
    add_points(user_id, POINTS["comment"])


def comments_df(issue_id):
    return _df("""SELECT c.text, c.created_at, COALESCE(u.full_name, 'Deleted user') AS name, u.role
                  FROM comments c LEFT JOIN users u ON u.id=c.user_id WHERE c.issue_id=? ORDER BY c.id""",
               (issue_id,))


# ----------------------------------------------------------------------------
# Notifications
# ----------------------------------------------------------------------------
def notify(user_id, message):
    if user_id:
        _exec("INSERT INTO notifications (user_id, message, created_at) VALUES (?,?,?)", (user_id, message, now_str()))


def notifications_df(user_id):
    return _df("SELECT id, message, is_read, created_at FROM notifications WHERE user_id=? ORDER BY id DESC LIMIT 50",
               (user_id,))


def unread_count(user_id):
    if not user_id:
        return 0
    return _one("SELECT COUNT(*) AS c FROM notifications WHERE user_id=? AND is_read=0", (user_id,))["c"]


def mark_all_read(user_id):
    _exec("UPDATE notifications SET is_read=1 WHERE user_id=?", (user_id,))


def default_location():
    return DEFAULT_LOCATION

# ############################################################################
# 4. UI (STREAMLIT PAGES)
# ############################################################################

st.set_page_config(page_title=f"{APP_NAME} - Civic Issue Reporting", page_icon="🏙️", layout="wide")


# ----------------------------------------------------------------------------
# SETUP
# ----------------------------------------------------------------------------
@st.cache_resource
def setup_database(admin_password):
    # admin_password is part of the cache key -> changing it in Secrets re-runs this and updates the admin
    init_db(admin_password)
    return True


setup_database(get_secret("ADMIN_PASSWORD", "admin123"))

for k, v in {"user": None, "lang": "en", "report_nonce": 0, "flash": None, "page_no": 1, "pending_verify": None,
             "demo_otp": None, "theme": "🌙 Night", "live": True, "seen_issue_id": None, "seen_notif_id": None,
             "receipt": None, "font_size": "A"}.items():
    st.session_state.setdefault(k, v)

# Deep link: https://<your-app>.streamlit.app/?id=CE-261201-0019 opens that complaint directly
if not st.session_state.get("qp_done"):
    st.session_state.qp_done = True
    try:
        _qid = st.query_params.get("id")
    except Exception:
        _qid = None
    if _qid:
        st.session_state.goto = "track"
        st.session_state.track_q = str(_qid)


def captcha(key):
    """Simple maths question to stop spam bots. Returns (answer_text, correct_total)."""
    if f"cap_{key}" not in st.session_state:
        st.session_state[f"cap_{key}"] = (random.randint(2, 9), random.randint(2, 9))
    a, b = st.session_state[f"cap_{key}"]
    ans = st.text_input(f"🤖 Security check: what is {a} + {b}?", key=f"capin_{key}")
    return ans, a + b


def captcha_ok(key, ans, total) -> bool:
    ok = (ans or "").strip() == str(total)
    st.session_state.pop(f"cap_{key}", None)   # fresh question next time
    return ok


def site_url() -> str:
    url = get_setting("site_url", "") or get_secret("SITE_URL", "") or ""
    if not url:
        try:
            url = str(st.context.url or "")
        except Exception:
            url = ""
    return url.split("?")[0].rstrip("/")


def share_buttons(issue, key):
    """WhatsApp / X / Email share + copyable link, like on news & civic sites."""
    import urllib.parse as up
    tid = issue.get("tracking_id") or ""
    base = site_url()
    link = f"{base}/?id={tid}" if base else ""
    text = (f"Please support this civic complaint on {APP_NAME}: {issue.get('title', '')} "
            f"({issue.get('address', '')}). Tracking ID {tid}. {link}").strip()
    c = st.columns(4)
    c[0].link_button("🟢 WhatsApp", f"https://wa.me/?text={up.quote(text)}")
    c[1].link_button("✖ Post on X", f"https://twitter.com/intent/tweet?text={up.quote(text)}")
    c[2].link_button("📧 Email", f"mailto:?subject={up.quote('Civic complaint ' + tid)}&body={up.quote(text)}")
    with c[3].popover("🔗 Copy link"):
        st.code(link or tid, language=None)


def t(key):
    return T[st.session_state.lang].get(key, T["en"].get(key, key))


def current_user():
    u = st.session_state.user
    if u:  # refresh points / role from DB
        u = get_user(u["id"])
        st.session_state.user = u
    return u


def is_night() -> bool:
    mode = st.session_state.theme
    if mode == "🌙 Night":
        return True
    if mode == "☀️ Day":
        return False
    return now().hour >= 19 or now().hour < 6     # Auto: India time 7 PM - 6 AM = night


BASE_CSS = """
.block-container {padding-top: 2rem;}
.pill {padding: 2px 10px; border-radius: 12px; font-size: 0.78rem; font-weight: 600; display: inline-block;}
.hero {padding: 1.6rem 1.8rem; border-radius: 16px; color: white !important; margin-bottom: 1rem;
       background: linear-gradient(120deg, #1E40AF 0%, #2563EB 55%, #0EA5E9 100%);
       box-shadow: 0 8px 24px rgba(15, 35, 82, .35);}
.footer {margin-top: 2.5rem; padding: 1.4rem 0 .6rem; border-top: 1px solid rgba(128,128,160,.35);
         font-size: .9rem; opacity: .9;}
.footer a {text-decoration: none;}
.stApp .hero h1, .stApp .hero p, .hero h1, .hero p {color: white !important;}
.hero h1 {margin: 0 0 .3rem 0;}
.hero p {font-size: 1.05rem; margin: 0; opacity: .95;}
.small-muted {opacity: .7; font-size: .85rem;}
.tracking {font-family: monospace; font-size: 1.6rem; font-weight: 700; letter-spacing: 1px;}
.live-dot {display:inline-block; width:9px; height:9px; border-radius:50%; background:#E53935; margin-right:6px;
           animation: blink 1.2s infinite;}
@keyframes blink {50% {opacity: .2;}}
div[data-testid="stMetric"] {background: rgba(128,128,128,.10); border-radius: 12px; padding: 10px 14px;}
"""


def theme_css(night: bool) -> str:
    if night:   # deep navy with soft blue glows + faint dot grid
        bg = ("radial-gradient(rgba(148,180,255,.07) 1px, transparent 1.2px) 0 0 / 24px 24px, "
              "radial-gradient(1100px 620px at 8% -8%, rgba(37,99,235,.38), transparent 62%), "
              "radial-gradient(900px 560px at 108% 8%, rgba(14,165,233,.24), transparent 60%), "
              "radial-gradient(900px 700px at 50% 115%, rgba(79,70,229,.28), transparent 62%), "
              "linear-gradient(180deg, #06102A 0%, #0A1A3D 45%, #081533 100%)")
        side = "linear-gradient(180deg, #0B1E4A 0%, #0A1838 100%)"
        card, ink, muted, line = "rgba(20, 42, 96, .55)", "#EAF0FF", "#A9B8DA", "rgba(120, 150, 230, .28)"
        field = "rgba(9, 22, 56, .85)"
    else:       # light: airy blue-white with soft glows
        bg = ("radial-gradient(rgba(37,99,235,.06) 1px, transparent 1.2px) 0 0 / 24px 24px, "
              "radial-gradient(1000px 520px at 5% -10%, rgba(59,130,246,.16), transparent 60%), "
              "radial-gradient(800px 500px at 105% 5%, rgba(14,165,233,.12), transparent 60%), "
              "linear-gradient(180deg, #F3F7FF 0%, #EEF4FE 100%)")
        side = "linear-gradient(180deg, #E4EDFC 0%, #EDF3FD 100%)"
        card, ink, muted, line = "rgba(255,255,255,.78)", "#0F1E3D", "#4A5A7A", "rgba(37, 70, 140, .18)"
        field = "#FFFFFF"
    return f"""
.stApp {{background: {bg} !important; background-attachment: fixed !important; color: {ink} !important;}}
[data-testid="stAppViewContainer"], [data-testid="stHeader"], [data-testid="stBottomBlockContainer"],
[data-testid="stMain"] {{background: transparent !important;}}
[data-testid="stSidebar"], [data-testid="stSidebar"] > div {{background: {side} !important;}}
[data-testid="stSidebar"] {{border-right: 1px solid {line};}}
.stApp h1, .stApp h2, .stApp h3, .stApp h4, .stApp h5, .stApp p, .stApp li, .stApp label,
.stApp [data-testid="stMarkdownContainer"], .stApp [data-testid="stMetricValue"],
.stApp [data-testid="stWidgetLabel"], .stApp summary, .stApp .stTabs button p {{color: {ink} !important;}}
.stApp [data-testid="stCaptionContainer"], .stApp [data-testid="stMetricLabel"], .small-muted
  {{color: {muted} !important;}}
.stApp h1 {{letter-spacing: -.5px;}}
.stApp input, .stApp textarea, .stApp [data-baseweb="select"] > div, .stApp [data-baseweb="input"],
.stApp [data-testid="stFileUploaderDropzone"], .stApp [data-testid="stNumberInputContainer"]
  {{background: {field} !important; color: {ink} !important; border-color: {line} !important; border-radius: 10px;}}
.stApp .stButton > button, .stApp .stDownloadButton > button, .stApp [data-testid="stFormSubmitButton"] > button,
.stApp .stLinkButton > a
  {{background: {card}; color: {ink} !important; border: 1px solid {line}; border-radius: 10px;
    transition: transform .12s ease, box-shadow .12s ease;}}
.stApp .stButton > button:hover, .stApp .stLinkButton > a:hover
  {{transform: translateY(-1px); box-shadow: 0 6px 18px rgba(37, 99, 235, .25); border-color: #3B82F6;}}
.stApp .stButton > button[kind="primary"], .stApp [data-testid="stFormSubmitButton"] > button[kind="primary"]
  {{background: linear-gradient(135deg, #2563EB, #0EA5E9); color: #fff !important; border: 0;}}
.stApp [data-testid="stVerticalBlockBorderWrapper"], .stApp [data-testid="stExpander"] details,
.stApp [data-testid="stForm"]
  {{border-color: {line} !important; background: {card}; border-radius: 14px;
    backdrop-filter: blur(8px); -webkit-backdrop-filter: blur(8px);}}
.stApp div[data-testid="stMetric"] {{background: {card}; border: 1px solid {line}; border-radius: 14px;
    backdrop-filter: blur(8px); box-shadow: 0 4px 16px rgba(2, 8, 30, {'.35' if night else '.06'});}}
.stApp [data-testid="stMetricValue"] {{font-weight: 700;}}
.stApp .stTabs [data-baseweb="tab-highlight"] {{background: #3B82F6;}}
.stApp code {{background: {field}; color: {ink};}}
.stApp a {{color: {'#7DB3FF' if night else '#1D4ED8'};}}
.stApp hr {{border-color: {line};}}
"""


FONT_SIZES = {"A-": "14px", "A": "16px", "A+": "18.5px"}
st.markdown(f"<style>{BASE_CSS}{theme_css(is_night())}"
            f"html {{font-size: {FONT_SIZES.get(st.session_state.get('font_size', 'A'), '16px')};}}</style>",
            unsafe_allow_html=True)


def pill(text, color, text_color="white"):
    return f'<span class="pill" style="background:{color};color:{text_color} !important">{text}</span>'


def status_pill(status):
    return pill(status, STATUS_COLORS.get(status, "#555"), "black" if status == "In Progress" else "white")


def enrich(df: pd.DataFrame) -> pd.DataFrame:
    """Adds priority score, SLA and overdue columns."""
    if df.empty:
        for c in ["priority", "priority_label", "sla_days", "days_open", "overdue"]:
            df[c] = []
        return df
    df = df.copy()
    df["priority"] = df.apply(lambda r: priority_score(r["severity"], r["upvotes"], r["created_at"],
                                                       f"{r['title']} {r['description']}"), axis=1)
    df["priority_label"] = df["priority"].apply(priority_label)
    sla = df.apply(lambda r: sla_info(r["category"], r["status"], r["created_at"], r["resolved_at"]), axis=1)
    df["sla_days"] = [s[0] for s in sla]
    df["days_open"] = [s[1] for s in sla]
    df["overdue"] = [s[2] for s in sla]
    return df


def require_login():
    if not current_user():
        st.warning("🔒 " + t("need_login"))
        st.stop()


def require_admin():
    u = current_user()
    if not u or u["role"] != "admin":
        st.error("⛔ Only the admin can open this page.")
        st.stop()


def go(page_key):
    """Navigate to a page from a button (e.g. footer links)."""
    st.session_state.goto = page_key
    st.rerun()


def live_fragment(func, seconds=LIVE_REFRESH_SEC):
    """Runs func as an auto-refreshing fragment when Live mode is on (real-time data)."""
    return st.fragment(run_every=seconds if st.session_state.live else None)(func)


def time_ago(ts) -> str:
    d = parse_dt(ts)
    if not d:
        return ""
    sec = int((now() - d).total_seconds())
    if sec < 60:
        return "just now"
    if sec < 3600:
        return f"{sec // 60} min ago"
    if sec < 86400:
        return f"{sec // 3600} hr ago"
    return f"{sec // 86400} days ago"


def start_verification(user_id, resend=False):
    if resend and otp_wait_seconds(user_id) > 0:
        return
    ok, msg, demo_code = issue_otp(user_id)
    st.session_state.pending_verify = user_id
    st.session_state.demo_otp = demo_code
    st.session_state.verify_msg = msg


def verification_panel():
    uid = st.session_state.pending_verify
    u = get_user(uid)
    if not u:
        st.session_state.pending_verify = None
        return
    target = mask_contact(u["phone"] if u["verify_via"] == "sms" else u["email"])
    st.markdown(f"### ✉️ Verify your account")
    st.caption(f"6-digit OTP sent to **{target}** ({'SMS' if u['verify_via'] == 'sms' else 'Email'}). "
               f"Valid for {OTP_VALID_MIN} minutes.")
    if st.session_state.get("demo_otp"):
        st.info(f"🧪 {st.session_state.get('verify_msg', 'Demo mode')}.\n\n"
                f"Your OTP is **{st.session_state.demo_otp}**")
    with st.form("otp_form", clear_on_submit=True):
        code = st.text_input("Enter 6-digit OTP", max_chars=6)
        if st.form_submit_button("✅ Verify", type="primary"):
            ok, msg = check_otp(uid, code)
            if ok:
                st.session_state.pending_verify = None
                st.session_state.demo_otp = None
                st.session_state.user = get_user(uid)
                st.session_state.flash = "🎉 Account verified! You are now logged in."
                st.rerun()
            else:
                st.error(msg)
    wait = otp_wait_seconds(uid)
    c1, c2 = st.columns(2)
    if c1.button(f"🔁 Resend OTP" + (f" ({wait}s)" if wait else ""), disabled=wait > 0):
        start_verification(uid, resend=True)
        st.rerun()
    if c2.button("✖ Cancel"):
        st.session_state.pending_verify = None
        st.session_state.demo_otp = None
        st.rerun()


def forgot_password_panel():
    rid = st.session_state.get("reset_uid")
    if not rid:
        with st.form("forgot_form"):
            who = st.text_input("Your username or email")
            if st.form_submit_button("📩 Send reset OTP"):
                u = find_user(who)
                if not u:
                    st.error("No account found with this username / email.")
                elif u["role"] == "admin" and not u.get("email"):
                    st.info("Admin password is changed from Streamlit → Settings → Secrets (ADMIN_PASSWORD).")
                elif u.get("is_blocked"):
                    st.error("⛔ This account is blocked. Please contact the admin.")
                elif otp_wait_seconds(u["id"]) > 0:
                    st.warning(f"Please wait {otp_wait_seconds(u['id'])} seconds before requesting a new OTP.")
                else:
                    ok, msg, code = issue_otp(u["id"], purpose="reset")
                    st.session_state.reset_uid = u["id"]
                    st.session_state.reset_msg = msg
                    st.session_state.reset_demo = code
                    st.rerun()
        return
    u = get_user(rid)
    if not u:
        st.session_state.reset_uid = None
        return
    st.caption(f"🔑 {st.session_state.get('reset_msg', '')}")
    if st.session_state.get("reset_demo"):
        st.info(f"🧪 Demo mode — your reset OTP is **{st.session_state.reset_demo}**")
    with st.form("reset_form", clear_on_submit=True):
        code = st.text_input("Reset OTP", max_chars=6)
        npw = st.text_input("New password (min 6)", type="password")
        npw2 = st.text_input("Confirm new password", type="password")
        if st.form_submit_button("🔒 Reset password", type="primary"):
            if len(npw) < 6 or npw != npw2:
                st.error("Password must be 6+ characters and both must match.")
            else:
                ok, msg = check_otp(rid, code, mark_verified=True)
                if ok:
                    set_password(rid, npw)
                    st.session_state.reset_uid = None
                    st.session_state.reset_demo = None
                    st.session_state.flash = "✅ Password changed! Please login with your new password."
                    st.rerun()
                else:
                    st.error(msg)
    if st.button("✖ Cancel reset"):
        st.session_state.reset_uid = None
        st.session_state.reset_demo = None
        st.rerun()


# ----------------------------------------------------------------------------
# SIDEBAR: language, theme, live, auth, navigation
# ----------------------------------------------------------------------------
with st.sidebar:
    st.markdown(f"## 🏙️ {APP_NAME}")
    st.caption(TAGLINE)
    lang = st.radio("Language / भाषा", ["English", "हिंदी"], horizontal=True,
                    index=0 if st.session_state.lang == "en" else 1)
    st.session_state.lang = "en" if lang == "English" else "hi"
    themes = ["Auto", "☀️ Day", "🌙 Night"]
    new_theme = st.radio("🌗 Day / Night mode", themes, horizontal=True, index=themes.index(st.session_state.theme),
                         help="Auto = India time ke hisaab se: 7 PM se 6 AM tak Night mode")
    if new_theme != st.session_state.theme:
        st.session_state.theme = new_theme
        st.rerun()
    st.select_slider("🔠 Text size (accessibility)", ["A-", "A", "A+"], key="font_size")
    st.session_state.live = st.toggle("🔴 Live updates (real-time)", value=st.session_state.live,
                                      help=f"Har {LIVE_REFRESH_SEC} second mein naya data apne aap aata hai")

    user = current_user()
    if user and (not user.get("is_verified") or user.get("is_blocked")):
        if user.get("is_blocked"):
            st.session_state.flash = None
            st.error("⛔ Your account has been blocked by the admin.")
        else:
            st.session_state.pending_verify = user["id"]
        st.session_state.user = None
        user = None

    if user:
        st.success(f"{t('welcome')}, **{user['full_name']}**")
        st.markdown(f"{badge_for(user['points'])} · ⭐ **{user['points']}** pts"
                    + (" · 🛡️ Admin" if user["role"] == "admin" else " · 👤 Citizen"))
        if st.button(t("logout")):
            st.session_state.user = None
            st.session_state.goto = "home"
            st.rerun()
    elif st.session_state.pending_verify:
        verification_panel()
    else:
        tab_login, tab_signup, tab_forgot = st.tabs([t("login"), t("signup"), "Forgot?"])
        with tab_login:
            with st.form("login_form"):
                un = st.text_input(t("username") + " / Email")
                pw = st.text_input(t("password"), type="password")
                if st.form_submit_button(t("login")):
                    locked = login_lock_minutes(un)
                    u = None if locked else authenticate(un, pw)
                    if locked:
                        st.error(f"🔒 Too many wrong attempts. Try again in {locked} minute(s) "
                                 f"or use **Forgot?** to reset your password.")
                    elif not u:
                        record_login(un, False)
                        st.error("Invalid username or password")
                    elif u.get("is_blocked"):
                        st.error("⛔ Your account has been blocked by the admin.")
                    elif not u.get("is_verified"):
                        start_verification(u["id"], resend=True)
                        st.session_state.pending_verify = u["id"]
                        st.rerun()
                    else:
                        record_login(un, True)
                        st.session_state.user = get_user(u["id"])
                        st.session_state.goto = "admin" if u["role"] == "admin" else "home"
                        st.rerun()
            st.caption("Password bhool gaye? **Forgot?** tab kholo.")
        with tab_signup:
            if not setting_on("allow_signup"):
                st.info("🚫 New registrations are closed by the admin right now.")
            else:
                with st.form("signup_form"):
                    fn = st.text_input(t("full_name"))
                    un2 = st.text_input(t("username") + " (3-20 letters/numbers)")
                    em = st.text_input("Email")
                    ph = st.text_input("Mobile number (10 digits)")
                    via = st.radio("Verify account by", ["📧 Email OTP", "📱 SMS OTP"], horizontal=True)
                    pw2 = st.text_input(t("password") + " (min 6)", type="password")
                    pw3 = st.text_input("Confirm password", type="password")
                    agree = st.checkbox("I agree to the Privacy & Cookie policy")
                    cap_ans, cap_total = captcha("signup")
                    if st.form_submit_button(t("signup")):
                        phone = normalize_phone(ph) if ph.strip() else None
                        use_sms = via.startswith("📱")
                        if not fn.strip() or not re.fullmatch(r"[A-Za-z0-9_]{3,20}", un2 or ""):
                            st.error("Enter your name and a valid username.")
                        elif un2.strip().lower() in ("admin", "administrator", "root", "support"):
                            st.error("This username is reserved. Please choose another.")
                        elif not valid_email(em):
                            st.error("Enter a valid email address.")
                        elif email_taken(em):
                            st.error("This email is already registered. Please login.")
                        elif ph.strip() and not phone:
                            st.error("Enter a valid 10-digit Indian mobile number.")
                        elif use_sms and not phone:
                            st.error("Mobile number is required for SMS OTP.")
                        elif phone and phone_taken(phone):
                            st.error("This mobile number is already registered.")
                        elif len(pw2) < 6 or pw2 != pw3:
                            st.error("Password must be 6+ characters and both must match.")
                        elif not agree:
                            st.error("Please accept the Privacy & Cookie policy.")
                        elif not captcha_ok("signup", cap_ans, cap_total):
                            st.error("🤖 Security check answer is wrong. Please try the new question.")
                        else:
                            uid = create_user(un2, fn.strip(), pw2, email=em, phone=phone, verified=False,
                                              verify_via="sms" if use_sms else "email")
                            if uid is None:
                                st.error("Username already taken.")
                            else:
                                start_verification(uid)
                                st.rerun()
        with tab_forgot:
            forgot_password_panel()

    st.markdown("---")
    # Role based menu: guest < citizen < admin
    if user and user["role"] == "admin":
        pages = ["admin", "home", "analytics", "issues", "map", "track", "report", "leaderboard", "profile"]
    elif user:
        pages = ["home", "report", "track", "profile", "issues", "map", "leaderboard"]
    else:
        pages = ["home", "issues", "map", "track"]
    pages += ["faq", "contact", "privacy", "about"]
    goto = st.session_state.pop("goto", None)
    if goto in pages:
        st.session_state.nav = goto
    if st.session_state.get("nav") not in pages:
        st.session_state.nav = pages[0]
    page = st.radio("Navigate", pages, format_func=t, label_visibility="collapsed", key="nav")

    # Real-time alerts: new reports + my notifications pop up as toasts
    def _live_alerts():
        latest = _one("SELECT id, tracking_id, title, category FROM issues ORDER BY id DESC LIMIT 1")
        if latest:
            seen = st.session_state.seen_issue_id
            if seen is not None and latest["id"] > seen:
                icon = CATEGORIES.get(latest["category"], {}).get("icon", "📌")
                st.toast(f"🆕 New report {latest['tracking_id']}: {icon} {latest['title']}")
            st.session_state.seen_issue_id = latest["id"]
        u = st.session_state.user
        if u:
            n = _one("SELECT id, message FROM notifications WHERE user_id=? ORDER BY id DESC LIMIT 1", (u["id"],))
            if n:
                if st.session_state.seen_notif_id is not None and n["id"] > st.session_state.seen_notif_id:
                    st.toast(n["message"].replace("**", ""), icon="🔔")
                st.session_state.seen_notif_id = n["id"]
            unread = unread_count(u["id"])
            if unread:
                st.markdown(f"🔔 **{unread}** new notification(s) → *My Profile*")
        if st.session_state.live:
            st.markdown(f'<span class="small-muted"><span class="live-dot"></span>Live · updated '
                        f'{now():%H:%M:%S} IST</span>', unsafe_allow_html=True)

    live_fragment(_live_alerts, 15)()

    st.markdown("---")
    st.markdown("**Status legend**")
    st.markdown(" ".join(status_pill(s) for s in STATUSES), unsafe_allow_html=True)

if st.session_state.flash:
    st.success(st.session_state.flash)
    st.session_state.flash = None

_announcement = get_setting("announcement", "").strip()
if _announcement:
    st.info(f"📢 {_announcement}")

if setting_on("maintenance", default=False) and not (user and user["role"] == "admin"):
    st.markdown(f'<div class="hero"><h1>🛠️ Under maintenance</h1><p>{APP_NAME} is being upgraded. '
                f'Please check back soon.</p></div>', unsafe_allow_html=True)
    st.stop()


# ----------------------------------------------------------------------------
# REUSABLE ISSUE CARD
# ----------------------------------------------------------------------------
def issue_card(r, upvoted: set, key: str, compact=False):
    user = st.session_state.user
    iid = int(r["id"])
    icon = CATEGORIES.get(r["category"], {}).get("icon", "📌")
    tid = r.get("tracking_id") or f"#{iid}"
    is_owner_or_admin = bool(user) and (user["role"] == "admin" or r["reporter_id"] == user["id"])
    # Privacy: traffic-violation photos & vehicle numbers are visible only to the reporter and admins
    can_see_photo = r["category"] not in SENSITIVE_CATEGORIES or is_owner_or_admin
    with st.container(border=True):
        left, right = st.columns([3, 1])
        with left:
            st.markdown(f"#### {icon} {r['title']}")
            st.markdown(f'<span class="small-muted">🆔 Tracking ID: <b>{tid}</b></span>', unsafe_allow_html=True)
            tags = [status_pill(r["status"]), pill(r["severity"], "#5E35B1"), pill(r["priority_label"], "#37474F")]
            if r["overdue"]:
                tags.append(pill(f"⏰ Overdue ({r['days_open']}d / SLA {r['sla_days']}d)", "#B71C1C"))
            st.markdown(" ".join(tags), unsafe_allow_html=True)
            if not compact:
                st.write(r["description"])
            st.markdown(f'<span class="small-muted">📍 {r["address"]} · 🏛️ {r["department"]} · 🗺️ {r["zone"]} · '
                        f'👤 {r["reporter_name"]} · 🕒 {r["created_at"][:16]} · 💬 {r["comment_count"]}</span>',
                        unsafe_allow_html=True)
            if r.get("vehicle_number") and is_owner_or_admin:
                st.markdown(f"🚘 Vehicle number: **{r['vehicle_number']}** *(visible only to you & authorities)*")
            if r["admin_note"]:
                st.info(f"🏛️ Authority update: {r['admin_note']}")
        with right:
            if r["has_image"] and can_see_photo:
                st.image(get_image(iid), caption="Reported photo")
            elif r["has_image"]:
                st.caption("🔒 Photo shared only with authorities")
            if user:
                done = iid in upvoted
                own = r["reporter_id"] == user["id"]
                label = f"👍 {r['upvotes']}" + (" ✓" if done else "")
                if st.button(label, key=f"up_{key}_{iid}", disabled=done or own,
                             help="Your own issue" if own else "Upvote = this affects me too"):
                    upvote(iid, user["id"])
                    st.toast("Thanks! Upvote added 👍")
                    st.rerun()
            else:
                st.markdown(f"👍 **{r['upvotes']}** upvotes")

        if compact:
            return
        with st.expander("📜 Timeline, photos, comments & authority"):
            tab1, tab2, tab3, tab4 = st.tabs(["Timeline", "Before / After", "Comments", "🏛️ Sent to authority"])
            with tab1:
                stage = {"Reported": 0.25, "Acknowledged": 0.5, "In Progress": 0.75, "Resolved": 1.0, "Rejected": 1.0}
                st.progress(stage.get(r["status"], 0.25), text=f"Current status: {r['status']}")
                for h in history_df(iid).itertuples():
                    st.markdown(f"- **{h.status}** · {h.changed_at[:16]} · by *{h.changed_by}*"
                                + (f" — {h.note}" if h.note else ""))
            with tab2:
                c1, c2 = st.columns(2)
                with c1:
                    st.markdown("**Before**")
                    if r["has_image"] and can_see_photo:
                        st.image(get_image(iid))
                    else:
                        st.caption("No photo")
                with c2:
                    st.markdown("**After (resolution proof)**")
                    if r["has_resolution_image"]:
                        st.image(get_image(iid, "resolution"))
                    else:
                        st.caption("Not uploaded yet")
            with tab3:
                for c in comments_df(iid).itertuples():
                    who = f"🛡️ {c.name}" if c.role == "admin" else f"👤 {c.name}"
                    st.markdown(f"**{who}** · <span class='small-muted'>{c.created_at[:16]}</span><br>{c.text}",
                                unsafe_allow_html=True)
                if user:
                    with st.form(f"cm_{key}_{iid}", clear_on_submit=True):
                        txt = st.text_input("Add a comment", max_chars=300)
                        if st.form_submit_button("Post") and txt.strip():
                            add_comment(iid, user["id"], txt.strip())
                            st.rerun()
            with tab4:
                authority_panel(r, show_letter=is_owner_or_admin, key=f"{key}_{iid}")
            st.markdown("**📣 Share**")
            share_buttons(dict(r), f"{key}_{iid}")

        # Citizen feedback after resolution
        if user and r["reporter_id"] == user["id"] and r["status"] == "Resolved" and pd.isna(r["rating"]):
            with st.form(f"rate_{key}_{iid}"):
                st.markdown("**⭐ Your issue was resolved! How satisfied are you?**")
                rating = st.slider("Rating", 1, 5, 4)
                fb = st.text_input("Feedback (optional)")
                if st.form_submit_button("Submit feedback"):
                    rate_issue(iid, rating, fb)
                    st.rerun()


def authority_panel(r, show_letter=True, key=""):
    """Shows where the complaint was forwarded + official portals + ready complaint letter."""
    fw = forwards_df(int(r["id"]))
    if fw.empty:
        st.caption("Not forwarded yet.")
    else:
        badge = {"sent": "✅ Sent", "failed": "❌ Failed", "simulated": "🧪 Demo (not sent)", "ready": "📋 Ready to file"}
        latest = fw.drop_duplicates("channel")
        for f in latest.itertuples():
            st.markdown(f"- **{f.channel}** — {badge.get(f.status, f.status)} "
                        f"<span class='small-muted'>· {str(f.created_at)[:16]}</span>", unsafe_allow_html=True)
    st.markdown("**Official channels for this problem:**")
    for name, url, note in channels_for(r["category"]):
        st.markdown(f"- [{name}]({url}) — {note}" if url else f"- **{name}** — {note}")
    if show_letter:
        issue = dict(r) if not isinstance(r, dict) else r
        letter = complaint_text(issue)
        st.markdown("**📝 Ready complaint letter** (copy button top-right → portal pe paste karo):")
        st.code(letter, language=None)
        st.download_button("⬇️ Download complaint letter (.txt)", letter,
                           f"{issue.get('tracking_id') or 'complaint'}.txt", "text/plain", key=f"dl_{key}")


def deck_map(df, mode="scatter", height=480):
    """Interactive PyDeck map: coloured dots or heatmap."""
    if df.empty:
        st.info("Nothing to show on the map.")
        return
    d = df[["id", "tracking_id", "title", "category", "status", "upvotes", "address", "latitude", "longitude",
            "priority"]].copy()
    d["color"] = d["status"].map(lambda s: STATUS_RGB.get(s, [80, 80, 80]) + [200])
    d["radius"] = 60 + d["upvotes"] * 12
    view = pdk.ViewState(latitude=float(d["latitude"].mean()), longitude=float(d["longitude"].mean()), zoom=10.3)
    if mode == "heat":
        layers = [pdk.Layer("HeatmapLayer", data=d, get_position="[longitude, latitude]",
                            get_weight="priority", radius_pixels=60, opacity=0.8)]
        tooltip = None
    else:
        layers = [pdk.Layer("ScatterplotLayer", data=d, get_position="[longitude, latitude]",
                            get_fill_color="color", get_radius="radius", radius_min_pixels=5,
                            radius_max_pixels=30, pickable=True, stroked=True, get_line_color=[255, 255, 255],
                            line_width_min_pixels=1)]
        tooltip = {"html": "<b>{tracking_id}</b><br/><b>{title}</b><br/>{category}<br/>Status: {status}<br/>👍 {upvotes}<br/>{address}"}
    style = "https://basemaps.cartocdn.com/gl/dark-matter-gl-style/style.json" if is_night() else None
    st.pydeck_chart(pdk.Deck(layers=layers, initial_view_state=view, tooltip=tooltip, map_style=style), height=height)


# ----------------------------------------------------------------------------
# PAGE: HOME
# ----------------------------------------------------------------------------
def page_home():
    st.markdown(f'<div class="hero"><h1>🏙️ {APP_NAME}</h1><p>{t("hero")}</p></div>', unsafe_allow_html=True)

    def _live_stats():
        d = enrich(issues_df())
        total = len(d)
        res = d[d["status"] == "Resolved"]
        opn = d[d["status"].isin(OPEN_STATUSES)]
        avg = res["days_open"].mean() if len(res) else 0
        week_ago = (now() - timedelta(days=7)).strftime("%Y-%m-%d")
        today = now().strftime("%Y-%m-%d")
        c = st.columns(6)
        c[0].metric("Total Issues", total, f"+{(d['created_at'] >= week_ago).sum()} this week")
        c[1].metric("Open", len(opn), f"+{(d['created_at'] >= today).sum()} today")
        c[2].metric("Resolved", len(res))
        c[3].metric("Resolution Rate", f"{len(res) / total * 100:.0f}%" if total else "0%")
        c[4].metric("Avg Fix Time", f"{avg:.1f} days")
        c[5].metric("Overdue (SLA)", int(opn["overdue"].sum()))
        if st.session_state.live:
            st.markdown(f'<span class="small-muted"><span class="live-dot"></span>LIVE — auto-updates every '
                        f'{LIVE_REFRESH_SEC}s · last update {now():%H:%M:%S} IST</span>', unsafe_allow_html=True)

    live_fragment(_live_stats)()

    df = enrich(issues_df())
    open_ = df[df["status"].isin(OPEN_STATUSES)]
    left, right = st.columns([3, 2])
    with left:
        st.subheader("🗺️ Live issues")
        deck_map(open_ if len(open_) else df, height=380)
    with right:
        def _live_feed():
            st.subheader("📡 Live feed")
            feed = _df("""SELECT i.tracking_id, i.title, i.category, i.status, i.address, i.created_at, i.updated_at
                          FROM issues i ORDER BY i.updated_at DESC LIMIT 6""")
            if feed.empty:
                st.caption("No activity yet. New complaints will appear here live.")
            for f in feed.itertuples():
                icon = CATEGORIES.get(f.category, {}).get("icon", "📌")
                st.markdown(f"{icon} **{f.title}** {status_pill(f.status)}<br>"
                            f"<span class='small-muted'>{f.tracking_id} · 📍 {f.address} · "
                            f"{time_ago(f.updated_at)}</span>", unsafe_allow_html=True)

        live_fragment(_live_feed)()

    st.subheader("🔥 Most urgent open issues")
    upvoted = user_upvotes(st.session_state.user["id"]) if st.session_state.user else set()
    if open_.empty:
        st.info("🎉 No open complaints right now. Seen a problem in your area? Login and be the first to report it!")
    cols = st.columns(2)
    for i, (_, r) in enumerate(open_.sort_values("priority", ascending=False).head(4).iterrows()):
        with cols[i % 2]:
            issue_card(r, upvoted, "home", compact=True)

    st.subheader("How it works")
    s = st.columns(4)
    s[0].markdown("**1. 📸 Report**\n\nPhoto + location upload karo. Category apne aap suggest hogi.")
    s[1].markdown("**2. 🆔 Tracking ID**\n\nHar complaint ko ek unique ID milti hai, jaise CE-261201-0019.")
    s[2].markdown("**3. 🏛️ Auto-forward**\n\nComplaint sahi department ko email ho jaati hai + govt portal ka ready letter.")
    s[3].markdown("**4. ✅ Resolved**\n\nLive status, email/SMS update, before/after photo aur feedback.")


# ----------------------------------------------------------------------------
# PAGE: REPORT
# ----------------------------------------------------------------------------
def page_report():
    st.title(t("report"))
    require_login()
    user = current_user()

    if not setting_on("allow_reports") and user["role"] != "admin":
        st.warning("🚫 New complaints are temporarily paused by the admin. Please try again later.")
        return
    recent = recent_report_count(user["id"])
    if recent >= MAX_REPORTS_PER_HOUR and user["role"] != "admin":
        st.error(f"🚫 Spam protection: you can submit max {MAX_REPORTS_PER_HOUR} reports per hour. Try later.")
        return

    rc = st.session_state.receipt
    if rc:
        issue = get_issue(rc["issue_id"])
        if issue:
            show_receipt(issue, rc["results"])
            if st.button("➕ Report another issue", type="primary"):
                st.session_state.receipt = None
                st.rerun()
            return
        st.session_state.receipt = None

    n = st.session_state.report_nonce
    lat_key, lon_key = f"lat_{n}", f"lon_{n}"
    st.session_state.setdefault(lat_key, default_location()[0])
    st.session_state.setdefault(lon_key, default_location()[1])

    st.markdown("#### 1️⃣ Photo")
    photo = st.file_uploader("Upload a photo of the problem (GPS location is read from the photo automatically)",
                             type=["jpg", "jpeg", "png", "webp"], key=f"photo_{n}")
    img_bytes = None
    if photo is not None:
        if photo.size > MAX_IMAGE_MB * 1024 * 1024:
            st.error(f"Photo must be under {MAX_IMAGE_MB} MB.")
        else:
            raw = photo.getvalue()
            try:
                img_bytes = compress_image(raw)
            except Exception:
                st.error("Could not read this image. Please upload a JPG/PNG.")
            gps = extract_gps(raw)
            if gps and st.session_state.get(f"gps_applied_{n}") != photo.file_id:
                st.session_state[lat_key], st.session_state[lon_key] = gps
                st.session_state[f"gps_applied_{n}"] = photo.file_id
                st.toast(f"📍 Location detected from photo: {gps[0]}, {gps[1]}")
            if img_bytes:
                st.image(img_bytes, width=320,
                         caption=f"Compressed {len(raw) // 1024} KB → {len(img_bytes) // 1024} KB")

    st.markdown("#### 2️⃣ Describe the problem")
    title = st.text_input("Issue title *", key=f"title_{n}", max_chars=100,
                          placeholder="e.g. Big pothole near bus stop")
    desc = st.text_area("Description *", key=f"desc_{n}", max_chars=1000,
                        placeholder="Kya problem hai, kab se hai, kisko dikkat ho rahi hai...")

    text = f"{title} {desc}"
    suggested, conf = suggest_category(text)
    urgent = detect_urgency(text)
    if title or desc:
        st.caption(f"🤖 AI suggestion → category: **{suggested}** (confidence {conf:.0%})")
    if urgent:
        st.warning(f"⚠️ Urgency words detected: *{', '.join(urgent)}* — severity set to High. Change if needed.")

    c1, c2 = st.columns(2)
    cats = list(CATEGORIES)
    category = c1.selectbox("Category", cats, index=cats.index(suggested))
    severity = c2.select_slider("Severity", SEVERITIES, value="High" if urgent else "Medium")
    info = CATEGORIES[category]
    st.caption(f"🏛️ Will be assigned to **{info['dept']}** · Target resolution (SLA): **{info['sla']} days** · "
               f"complaint will be auto-forwarded to the authority")
    if category in EMERGENCY_CATEGORIES or severity == "Critical":
        st.error(f"🚨 **Kisi ki jaan ko turant khatra hai?** Pehle **{EMERGENCY_NUMBER}** pe call karo "
                 f"(Police / Fire / Ambulance). Phir yahan report karo taaki record bane.")
    vehicle = ""
    if category in SENSITIVE_CATEGORIES:
        vehicle = st.text_input("🚘 Vehicle number (optional)", key=f"veh_{n}", max_chars=15,
                                placeholder="e.g. DL 3C AB 1234").strip().upper()
        st.caption("🔒 Privacy: is report ki photo aur vehicle number sirf authorities ko dikhega, public ko nahi.")

    st.markdown("#### 3️⃣ Location")
    map_ok, need_rerun = False, False
    if HAS_FOLIUM:
        try:
            st.caption("🖱️ Map par click karke exact location choose karo.")
            m = folium.Map(location=[st.session_state[lat_key], st.session_state[lon_key]], zoom_start=14)
            folium.Marker([st.session_state[lat_key], st.session_state[lon_key]], tooltip="Issue location",
                          icon=folium.Icon(color="red", icon="exclamation-sign")).add_to(m)
            out = st_folium(m, height=360, key=f"pick_{n}", returned_objects=["last_clicked"])
            map_ok = True
            click = (out or {}).get("last_clicked")
            if click:
                pt = (round(click["lat"], 6), round(click["lng"], 6))
                if st.session_state.get(f"click_applied_{n}") != pt:
                    st.session_state[f"click_applied_{n}"] = pt
                    st.session_state[lat_key], st.session_state[lon_key] = pt
                    need_rerun = True
        except Exception:
            map_ok = False  # map picker failed: fall back to manual latitude/longitude
    if need_rerun:
        st.rerun()
    if not map_ok:
        st.caption("💡 Google Maps par location long-press karke latitude, longitude copy karo.")

    c1, c2 = st.columns(2)
    lat = c1.number_input("Latitude", key=lat_key, format="%.6f", min_value=-90.0, max_value=90.0)
    lon = c2.number_input("Longitude", key=lon_key, format="%.6f", min_value=-180.0, max_value=180.0)
    address = st.text_input("Address / Landmark *", key=f"addr_{n}", placeholder="e.g. Sector 15, near City Mall")
    st.caption(f"🗺️ Auto-detected zone: **{nearest_zone(lat, lon)}**")
    if not map_ok:
        st.map(pd.DataFrame({"lat": [lat], "lon": [lon]}), zoom=13, height=250)

    # Duplicate detection
    dups = find_nearby(lat, lon, DUPLICATE_RADIUS_M, category)
    if not dups.empty:
        st.warning(f"🔁 {len(dups)} similar open issue(s) already reported within {DUPLICATE_RADIUS_M} m. "
                   "If it's the same problem, please upvote it instead of creating a duplicate.")
        upvoted = user_upvotes(user["id"])
        for _, d in dups.head(3).iterrows():
            cc1, cc2 = st.columns([4, 1])
            cc1.markdown(f"**{d['tracking_id']} · {d['title']}** · {d['distance_m']:.0f} m away · 👍 {d['upvotes']}")
            if cc2.button("👍 Same issue", key=f"dup_{n}_{d['id']}",
                          disabled=int(d["id"]) in upvoted or d["reporter_id"] == user["id"]):
                upvote(int(d["id"]), user["id"])
                st.session_state.flash = f"Upvoted complaint {d['tracking_id']}. Thanks for avoiding a duplicate!"
                st.session_state.report_nonce += 1
                st.rerun()

    st.markdown("#### 4️⃣ Submit")
    anon = st.checkbox("Report anonymously (your name will be hidden publicly)", key=f"anon_{n}")
    if st.button("🚀 Submit Report", type="primary"):
        errors = []
        if len(title.strip()) < 5:
            errors.append("Title should be at least 5 characters.")
        if len(desc.strip()) < 10:
            errors.append("Description should be at least 10 characters.")
        if not address.strip():
            errors.append("Address / landmark is required.")
        if errors:
            for e in errors:
                st.error(e)
        else:
            iid = add_issue({
                "title": title.strip(), "description": desc.strip(), "category": category, "severity": severity,
                "latitude": lat, "longitude": lon, "address": address.strip(), "image": img_bytes,
                "reporter_id": user["id"], "reporter_username": user["username"], "is_anonymous": anon,
                "vehicle_number": vehicle,
            })
            with st.spinner("📤 Sending your complaint to the authority..."):
                results = forward_to_authority(iid, by=user["username"])
            issue = get_issue(iid)
            notify_reporter_external(issue, f"Your complaint has been registered.\nTracking ID: {issue['tracking_id']}\n"
                                            f"Issue: {issue['title']}\nDepartment: {issue['department']}")
            st.session_state.receipt = {"issue_id": iid, "results": results}
            st.session_state.report_nonce += 1
            st.balloons()
            st.rerun()


def show_receipt(issue, results):
    """Big confirmation with tracking ID + where the complaint was sent."""
    st.success("✅ Your complaint has been registered successfully!")
    with st.container(border=True):
        st.markdown("**Your Tracking ID** (save it to check status anytime):")
        st.markdown(f'<div class="tracking">🆔 {issue["tracking_id"]}</div>', unsafe_allow_html=True)
        st.code(issue["tracking_id"], language=None)
        c = st.columns(3)
        c[0].metric("Department", issue["department"])
        c[1].metric("Target (SLA)", f"{CATEGORIES.get(issue['category'], CATEGORIES['Other'])['sla']} day(s)")
        c[2].metric("Points earned", f"+{POINTS['report']}")
    st.markdown("#### 📤 Auto-forwarded to authority")
    icons = {"sent": "✅", "failed": "❌", "simulated": "🧪", "ready": "📋"}
    for ch, status, detail in results:
        if status == "ready":
            continue
        st.markdown(f"{icons.get(status, '•')} **{ch}** — {status}  \n<span class='small-muted'>{detail}</span>",
                    unsafe_allow_html=True)
    st.markdown("#### 🏛️ File it on the government portal too (1 minute)")
    st.caption("Sarkari portals pe complaint login aur OTP se hi hoti hai, isliye wahan aapko khud submit karna hoga. "
               "Neeche letter pehle se taiyaar hai: copy karo, portal kholo aur paste kar do.")
    st.markdown("#### 📣 Share & get support")
    share_buttons(issue, "receipt")
    authority_panel(issue, show_letter=True, key="receipt")


# ----------------------------------------------------------------------------
# PAGE: MAP
# ----------------------------------------------------------------------------
def page_map():
    st.title(t("map"))
    df = enrich(issues_df())
    c1, c2, c3 = st.columns(3)
    cats = c1.multiselect("Category", list(CATEGORIES), default=list(CATEGORIES))
    stats = c2.multiselect("Status", STATUSES, default=STATUSES)
    days = c3.slider("Reported in last N days", 1, 365, 90)
    since = (now() - timedelta(days=days)).strftime("%Y-%m-%d")
    f = df[df["category"].isin(cats) & df["status"].isin(stats) & (df["created_at"] >= since)]
    st.caption(f"Showing {len(f)} of {len(df)} issues")

    tab1, tab2, tab3, tab4 = st.tabs(["📍 Markers", "🔥 Heatmap (hotspots)", "📡 Near me", "🗺️ Zones"])
    with tab1:
        deck_map(f)
        st.caption("Hover over a dot for details. Dot colour = status, size = upvotes.")
    with tab2:
        deck_map(f, mode="heat")
        st.caption("Heatmap weighted by priority score — shows the city's problem hotspots for planning.")
    with tab3:
        cc1, cc2, cc3 = st.columns(3)
        my_lat = cc1.number_input("Your latitude", value=default_location()[0], format="%.6f")
        my_lon = cc2.number_input("Your longitude", value=default_location()[1], format="%.6f")
        radius = cc3.slider("Radius (km)", 0.5, 20.0, 3.0, 0.5)
        near = find_nearby(my_lat, my_lon, radius * 1000, open_only=False)
        st.write(f"**{len(near)}** issue(s) within {radius} km")
        if not near.empty:
            near = enrich(near)
            deck_map(near, height=380)
            st.dataframe(near[["id", "title", "category", "status", "distance_m", "upvotes"]], hide_index=True)
    with tab4:
        if f.empty:
            st.info("No data.")
        else:
            z = f.groupby("zone").agg(total=("id", "count"),
                                      open=("status", lambda s: s.isin(OPEN_STATUSES).sum()),
                                      resolved=("status", lambda s: (s == "Resolved").sum()),
                                      overdue=("overdue", "sum")).reset_index()
            z["resolution_rate_%"] = (z["resolved"] / z["total"] * 100).round(0)
            st.dataframe(z.sort_values("open", ascending=False), hide_index=True)
            st.bar_chart(z.set_index("zone")[["open", "resolved"]])


# ----------------------------------------------------------------------------
# PAGE: ALL ISSUES
# ----------------------------------------------------------------------------
def page_issues():
    st.title(t("issues"))
    df = enrich(issues_df())
    user = st.session_state.user
    upvoted = user_upvotes(user["id"]) if user else set()

    c1, c2, c3, c4 = st.columns([2, 1, 1, 1])
    q = c1.text_input("🔍 Search", placeholder="Title, description, area, ID...")
    cat = c2.selectbox("Category", ["All"] + list(CATEGORIES))
    status = c3.selectbox("Status", ["All", "Open only"] + STATUSES)
    sort = c4.selectbox("Sort by", ["Priority", "Newest", "Most upvoted", "Most discussed", "Oldest open"])
    c5, c6, c7 = st.columns(3)
    zone = c5.selectbox("Zone", ["All"] + list(ZONES))
    sev = c6.selectbox("Severity", ["All"] + SEVERITIES)
    overdue_only = c7.toggle("⏰ Only overdue (SLA breached)")

    if q:
        ql = q.lower().lstrip("#")
        df = df[df["title"].str.lower().str.contains(ql, regex=False) |
                df["description"].str.lower().str.contains(ql, regex=False) |
                df["address"].str.lower().str.contains(ql, regex=False) |
                (df["id"].astype(str) == ql)]
    if cat != "All":
        df = df[df["category"] == cat]
    if status == "Open only":
        df = df[df["status"].isin(OPEN_STATUSES)]
    elif status != "All":
        df = df[df["status"] == status]
    if zone != "All":
        df = df[df["zone"] == zone]
    if sev != "All":
        df = df[df["severity"] == sev]
    if overdue_only:
        df = df[df["overdue"]]

    df = {"Priority": lambda d: d.sort_values("priority", ascending=False),
          "Newest": lambda d: d.sort_values("created_at", ascending=False),
          "Most upvoted": lambda d: d.sort_values("upvotes", ascending=False),
          "Most discussed": lambda d: d.sort_values("comment_count", ascending=False),
          "Oldest open": lambda d: d[d["status"].isin(OPEN_STATUSES)].sort_values("created_at")}[sort](df)

    per_page = 8
    pages = max(1, -(-len(df) // per_page))
    cc1, cc2 = st.columns([3, 1])
    cc1.caption(f"{len(df)} issue(s) found")
    page_no = cc2.number_input("Page", 1, pages, 1, label_visibility="collapsed")
    for _, r in df.iloc[(page_no - 1) * per_page: page_no * per_page].iterrows():
        issue_card(r, upvoted, "list")
    st.caption(f"Page {page_no} of {pages}")

    if user and user["role"] == "admin":   # data export is an admin-only feature
        st.download_button("⬇️ Download filtered list (CSV)",
                           df.drop(columns=["has_image", "has_resolution_image", "reporter_id"]).to_csv(index=False),
                           "civiceye_issues.csv", "text/csv")


# ----------------------------------------------------------------------------
# PAGE: TRACK
# ----------------------------------------------------------------------------
def page_track():
    st.title(t("track"))
    q = st.text_input("Enter your Tracking ID", placeholder="e.g. CE-261201-0019", key="track_q")
    if not q.strip():
        latest = _one("SELECT tracking_id FROM issues ORDER BY id DESC LIMIT 1")
        st.info("Complaint submit karne par jo Tracking ID mili thi, wo yahan daalo."
                + (f" Example: **{latest['tracking_id']}**" if latest else ""))
        return
    issue = get_issue_by_tracking(q)
    if not issue:
        st.error("❌ No complaint found with this Tracking ID. Please check and try again.")
        return
    st.markdown(f'<div class="tracking">🆔 {issue["tracking_id"]}</div>', unsafe_allow_html=True)

    def _live_status():
        fresh = get_issue(issue["id"])
        if not fresh:
            st.warning("This complaint was removed.")
            return
        rr = enrich(pd.DataFrame([fresh])).iloc[0]
        c = st.columns(4)
        c[0].metric("Status", rr["status"])
        c[1].metric("Days " + ("taken" if rr["status"] == "Resolved" else "open"), rr["days_open"])
        c[2].metric("SLA target", f"{rr['sla_days']} days", "Overdue" if rr["overdue"] else "On track",
                    delta_color="inverse" if rr["overdue"] else "normal")
        c[3].metric("Priority", rr["priority_label"])
        steps = ["Reported", "Acknowledged", "In Progress", "Resolved"]
        cur = steps.index(rr["status"]) if rr["status"] in steps else 0
        st.markdown(" ➜ ".join(f"**✅ {s_}**" if i <= cur and rr["status"] != "Rejected" else f"⚪ {s_}"
                               for i, s_ in enumerate(steps)) + ("  ·  ❌ **Rejected**" if rr["status"] == "Rejected" else ""))
        if st.session_state.live:
            st.markdown(f'<span class="small-muted"><span class="live-dot"></span>Live status · '
                        f'{now():%H:%M:%S} IST</span>', unsafe_allow_html=True)

    live_fragment(_live_status)()
    r = enrich(pd.DataFrame([get_issue(issue["id"])])).iloc[0]
    st.markdown("**📣 Share this complaint** — more support = faster action")
    share_buttons(issue, "track")
    sla, days, overdue = r["sla_days"], r["days_open"], r["overdue"]
    c = st.columns(4)
    c[0].metric("Status", r["status"])
    c[1].metric("Days " + ("taken" if r["status"] == "Resolved" else "open"), days)
    c[2].metric("SLA target", f"{sla} days", "Overdue" if overdue else "On track",
                delta_color="inverse" if overdue else "normal")
    c[3].metric("Priority", r["priority_label"])
    upvoted = user_upvotes(st.session_state.user["id"]) if st.session_state.user else set()
    issue_card(r, upvoted, "track")


# ----------------------------------------------------------------------------
# PAGE: ANALYTICS
# ----------------------------------------------------------------------------
def page_analytics():
    require_admin()
    st.title(t("analytics"))
    df = enrich(issues_df())
    if df.empty:
        st.info("No data yet.")
        return
    df["created_date"] = pd.to_datetime(df["created_at"]).dt.date
    resolved = df[df["status"] == "Resolved"].copy()
    resolved["resolved_date"] = pd.to_datetime(resolved["resolved_at"]).dt.date

    sla_ok = (resolved["days_open"] <= resolved["sla_days"]).mean() * 100 if len(resolved) else 0
    rated = df["rating"].dropna()
    c = st.columns(5)
    c[0].metric("Total reports", len(df))
    c[1].metric("Resolved", len(resolved))
    c[2].metric("Avg resolution", f"{resolved['days_open'].mean():.1f} d" if len(resolved) else "-")
    c[3].metric("SLA compliance", f"{sla_ok:.0f}%")
    c[4].metric("Citizen satisfaction", f"{rated.mean():.1f} ⭐" if len(rated) else "-")

    tabs = st.tabs(["📈 Trends", "🏷️ Categories", "🏛️ Departments", "🗺️ Zones", "😊 Satisfaction"])
    with tabs[0]:
        rng = pd.date_range(end=now().date(), periods=45).date
        rep = df.groupby("created_date").size().reindex(rng, fill_value=0)
        res = resolved.groupby("resolved_date").size().reindex(rng, fill_value=0)
        trend = pd.DataFrame({"Reported": rep.values, "Resolved": res.values}, index=pd.to_datetime(rng))
        st.markdown("**Daily reported vs resolved (last 45 days)**")
        st.line_chart(trend)
        st.markdown("**Cumulative backlog (open issues over time)**")
        st.area_chart((trend["Reported"] - trend["Resolved"]).cumsum().rename("Backlog"))
    with tabs[1]:
        g = df.groupby("category").agg(total=("id", "count"), upvotes=("upvotes", "sum"),
                                       open=("status", lambda s: s.isin(OPEN_STATUSES).sum())).reset_index()
        avg = resolved.groupby("category")["days_open"].mean().round(1).rename("avg_fix_days")
        g = g.merge(avg, on="category", how="left")
        g["sla_days"] = g["category"].map(lambda x: CATEGORIES[x]["sla"])
        st.bar_chart(g.set_index("category")[["total", "open"]])
        st.dataframe(g.sort_values("total", ascending=False), hide_index=True)
        st.markdown("**Severity mix by category**")
        st.bar_chart(pd.crosstab(df["category"], df["severity"])[[s for s in SEVERITIES if s in df["severity"].values]])
    with tabs[2]:
        d = df.groupby("department").agg(total=("id", "count"),
                                         resolved=("status", lambda s: (s == "Resolved").sum()),
                                         overdue=("overdue", "sum"), avg_rating=("rating", "mean")).reset_index()
        d = d.merge(resolved.groupby("department")["days_open"].mean().round(1).rename("avg_fix_days"),
                    on="department", how="left")
        d["resolution_rate_%"] = (d["resolved"] / d["total"] * 100).round(0)
        d["avg_rating"] = d["avg_rating"].round(1)
        st.markdown("**Department performance scorecard**")
        st.dataframe(d.sort_values("resolution_rate_%", ascending=False), hide_index=True)
        st.bar_chart(d.set_index("department")["resolution_rate_%"])
    with tabs[3]:
        z = df.groupby(["zone", "status"]).size().unstack(fill_value=0)
        st.bar_chart(z)
        st.dataframe(z)
    with tabs[4]:
        if len(rated):
            st.bar_chart(rated.astype(int).value_counts().sort_index().rename("count"))
            fb = df.dropna(subset=["feedback"])
            fb = fb[fb["feedback"].str.strip() != ""]
            for r in fb.itertuples():
                st.markdown(f"- {'⭐' * int(r.rating)} **#{r.id}** — {r.feedback}")
        else:
            st.info("No ratings yet.")


# ----------------------------------------------------------------------------
# PAGE: LEADERBOARD
# ----------------------------------------------------------------------------
def page_leaderboard():
    st.title(t("leaderboard"))
    st.caption(f"Points: report +{POINTS['report']} · your issue resolved +{POINTS['issue_resolved']} · "
               f"comment +{POINTS['comment']} · upvote +{POINTS['upvote_given']}")
    lb = leaderboard_df(20)
    if lb.empty:
        st.info("No citizens yet.")
        return
    medals = ["🥇", "🥈", "🥉"]
    lb.insert(0, "rank", [medals[i] if i < 3 else str(i + 1) for i in range(len(lb))])
    lb["badge"] = lb["points"].apply(badge_for)
    st.dataframe(lb, hide_index=True)


# ----------------------------------------------------------------------------
# PAGE: PROFILE
# ----------------------------------------------------------------------------
def page_profile():
    st.title(t("profile"))
    require_login()
    user = current_user()
    c = st.columns(3)
    c[0].metric("Points", user["points"])
    c[1].metric("Badge", badge_for(user["points"]))
    mine = enrich(issues_df())
    mine = mine[mine["reporter_id"] == user["id"]]
    c[2].metric("My reports", len(mine), f"{(mine['status'] == 'Resolved').sum()} resolved")
    nb, need = next_badge(user["points"])
    if nb:
        st.progress(min(user["points"] / need, 1.0), text=f"{need - user['points']} points to unlock {nb}")

    if user.get("last_login"):
        st.caption(f"🕒 Last login: {str(user['last_login'])[:16]} IST · Member since {str(user['created_at'])[:10]}")
    tab1, tab2, tab3, tab4, tab5 = st.tabs([f"🔔 Notifications ({unread_count(user['id'])} new)", "📋 My issues",
                                            "✏️ Edit profile", "🔒 Change password", "⚠️ Delete account"])
    with tab1:
        notes = notifications_df(user["id"])
        if notes.empty:
            st.info("No notifications yet.")
        else:
            if st.button("Mark all as read"):
                mark_all_read(user["id"])
                st.rerun()
            for nrow in notes.itertuples():
                st.markdown(("🆕 " if not nrow.is_read else "") + f"{nrow.message} "
                            f"<span class='small-muted'>· {nrow.created_at[:16]}</span>", unsafe_allow_html=True)
    with tab2:
        if mine.empty:
            st.info("You haven't reported anything yet.")
        for _, r in mine.iterrows():
            issue_card(r, user_upvotes(user["id"]), "mine")
    with tab3:
        with st.form("edit_profile"):
            nm = st.text_input("Full name", value=user["full_name"] or "")
            ph = st.text_input("Mobile number", value=(user.get("phone") or "").replace("+91", ""))
            st.text_input("Email (cannot be changed)", value=user.get("email") or "", disabled=True)
            st.text_input("Username (cannot be changed)", value=user["username"], disabled=True)
            if st.form_submit_button("💾 Save profile", type="primary"):
                phone = normalize_phone(ph) if ph.strip() else None
                if len(nm.strip()) < 2:
                    st.error("Please enter your name.")
                elif ph.strip() and not phone:
                    st.error("Enter a valid 10-digit Indian mobile number.")
                elif phone and phone != user.get("phone") and phone_taken(phone):
                    st.error("This mobile number is used by another account.")
                else:
                    update_profile(user["id"], nm.strip(), phone)
                    st.session_state.flash = "✅ Profile updated."
                    st.rerun()
    with tab4:
        with st.form("change_pw", clear_on_submit=True):
            old = st.text_input("Current password", type="password")
            n1 = st.text_input("New password (min 6)", type="password")
            n2 = st.text_input("Confirm new password", type="password")
            if st.form_submit_button("🔒 Change password", type="primary"):
                if not authenticate(user["username"], old):
                    st.error("Current password is wrong.")
                elif len(n1) < 6 or n1 != n2:
                    st.error("New password must be 6+ characters and both must match.")
                elif n1 == old:
                    st.error("New password must be different from the old one.")
                else:
                    set_password(user["id"], n1)
                    st.session_state.flash = "✅ Password changed successfully."
                    st.rerun()
    with tab5:
        if user["role"] == "admin":
            st.info("The admin account cannot be deleted from here.")
        else:
            st.warning("Deleting your account removes your login, points and notifications. "
                       "Your complaints stay on the site (shown as 'Unknown') so the authority can still fix them.")
            with st.form("delete_me"):
                pw = st.text_input("Enter your password to confirm", type="password")
                sure = st.checkbox("Yes, permanently delete my account")
                if st.form_submit_button("🗑️ Delete my account"):
                    if not sure or not authenticate(user["username"], pw):
                        st.error("Please tick the box and enter the correct password.")
                    else:
                        delete_user(user["id"])
                        st.session_state.user = None
                        st.session_state.flash = "Your account has been deleted. Goodbye! 👋"
                        st.session_state.goto = "home"
                        st.rerun()


# ----------------------------------------------------------------------------
# PAGE: ADMIN
# ----------------------------------------------------------------------------
def page_admin():
    user = current_user()
    if not user or user["role"] != "admin":
        st.error("Admins only.")
        return
    st.title(t("admin"))
    ok_ = lambda b: "✅ On" if b else "🧪 Demo mode"
    st.caption(f"⚙️ Services — Email OTP/alerts: {ok_(email_configured())} · SMS OTP: {ok_(sms_configured())} · "
               f"Auto-email to authority: {ok_(bool(get_secret('AUTHORITY_EMAIL')) and email_configured())}  "
               f"(Streamlit → Manage app → Settings → Secrets)")
    df = enrich(issues_df())
    fb_new = int((feedback_df()["status"] == "New").sum()) if not feedback_df().empty else 0
    tabs = st.tabs(["🚨 Priority queue", "✏️ Manage issue", "📦 Bulk actions", "👥 Users", "⬇️ Export",
                    f"💬 Feedback ({fb_new} new)", "⚙️ Site settings"])

    with tabs[0]:
        q = df[df["status"].isin(OPEN_STATUSES)].sort_values(["overdue", "priority"], ascending=False)
        c = st.columns(3)
        c[0].metric("Open issues", len(q))
        c[1].metric("Overdue", int(q["overdue"].sum()))
        c[2].metric("Critical", int((q["severity"] == "Critical").sum()))
        st.dataframe(q[["id", "title", "category", "department", "zone", "severity", "upvotes", "priority",
                        "priority_label", "days_open", "sla_days", "overdue", "status"]], hide_index=True)

    with tabs[1]:
        if df.empty:
            st.info("No issues.")
        else:
            opts = {f"{r.tracking_id} · {r.title} ({r.status})": int(r.id) for r in df.itertuples()}
            iid = opts[st.selectbox("Select issue", list(opts))]
            r = df[df["id"] == iid].iloc[0]
            issue_card(r, set(), "admin", compact=True)
            with st.form("admin_update"):
                c1, c2, c3 = st.columns(3)
                new_status = c1.selectbox("Status", STATUSES, index=STATUSES.index(r["status"]))
                depts = sorted({v["dept"] for v in CATEGORIES.values()})
                new_dept = c2.selectbox("Department", depts,
                                        index=depts.index(r["department"]) if r["department"] in depts else 0)
                new_sev = c3.selectbox("Severity", SEVERITIES, index=SEVERITIES.index(r["severity"]))
                note = st.text_area("Public note for citizens", value=r["admin_note"] or "")
                proof = st.file_uploader("Resolution proof photo (after work)", type=["jpg", "jpeg", "png", "webp"])
                if st.form_submit_button("💾 Save & notify citizens", type="primary"):
                    proof_bytes = compress_image(proof.getvalue()) if proof else None
                    update_issue(iid, new_status, note.strip(), user["username"], new_dept, new_sev, proof_bytes)
                    st.session_state.flash = f"Complaint {r['tracking_id']} updated and citizens notified."
                    st.rerun()
            with st.expander("🏛️ Authority forwarding"):
                authority_panel(r, show_letter=True, key="admin")
                if st.button("📤 Re-send to authority now"):
                    res = forward_to_authority(iid, by=user["username"])
                    st.session_state.flash = "Forwarded: " + ", ".join(f"{c} ({s_})" for c, s_, _ in res if s_ != "ready")
                    st.rerun()
            with st.expander("🗑️ Danger zone"):
                if st.checkbox("I confirm this is spam / fake", key=f"del_ok_{iid}"):
                    if st.button("Delete issue permanently"):
                        delete_issue(iid)
                        st.session_state.flash = f"Issue #{iid} deleted."
                        st.rerun()

    with tabs[2]:
        open_df = df[df["status"].isin(OPEN_STATUSES)]
        ids = st.multiselect("Select issues", open_df["id"].tolist(),
                             format_func=lambda i: f"#{i} · {open_df.loc[open_df['id'] == i, 'title'].iloc[0]}")
        c1, c2 = st.columns([1, 2])
        bstatus = c1.selectbox("New status", STATUSES, key="bulk_status")
        bnote = c2.text_input("Note", key="bulk_note")
        if st.button("Apply to selected", disabled=not ids):
            bulk_update(ids, bstatus, bnote, user["username"])
            st.session_state.flash = f"{len(ids)} issue(s) updated."
            st.rerun()

    with tabs[3]:
        users = users_df()
        c = st.columns(4)
        c[0].metric("Total users", len(users))
        c[1].metric("Verified", int(users["is_verified"].fillna(0).astype(int).sum()))
        c[2].metric("Blocked", int(users["is_blocked"].fillna(0).astype(int).sum()))
        c[3].metric("Admins", int((users["role"] == "admin").sum()))
        st.dataframe(users, hide_index=True)
        others = users[users["id"] != user["id"]]
        if others.empty:
            st.info("No other users yet.")
        else:
            uid = st.selectbox("Select user to manage", others["id"].tolist(),
                               format_func=lambda i: f"{others.loc[others['id'] == i, 'username'].iloc[0]} "
                                                     f"({others.loc[others['id'] == i, 'role'].iloc[0]})")
            sel = get_user(uid)
            c1, c2, c3, c4 = st.columns(4)
            role = c1.selectbox("Role", ["citizen", "admin"], index=0 if sel["role"] == "citizen" else 1)
            if c1.button("Update role"):
                set_role(uid, role)
                st.session_state.flash = f"{sel['username']} is now {role}."
                st.rerun()
            if sel.get("is_blocked"):
                if c2.button("✅ Unblock user"):
                    set_blocked(uid, False)
                    st.session_state.flash = f"{sel['username']} unblocked."
                    st.rerun()
            elif c2.button("⛔ Block user"):
                set_blocked(uid, True)
                st.session_state.flash = f"{sel['username']} blocked. They can no longer log in."
                st.rerun()
            if not sel.get("is_verified") and c3.button("✔ Mark verified"):
                _exec("UPDATE users SET is_verified=1 WHERE id=?", (uid,))
                st.session_state.flash = f"{sel['username']} marked as verified."
                st.rerun()
            if c4.checkbox("Confirm delete", key=f"udel_{uid}") and c4.button("🗑️ Delete user"):
                delete_user(uid)
                st.session_state.flash = f"User {sel['username']} deleted (their complaints are kept)."
                st.rerun()

    with tabs[4]:
        export = df.drop(columns=["has_image", "has_resolution_image"])
        st.download_button("⬇️ All issues (CSV)", export.to_csv(index=False), "civiceye_all_issues.csv", "text/csv")
        st.download_button("⬇️ All issues (JSON)", export.to_json(orient="records", indent=2),
                           "civiceye_all_issues.json", "application/json")
        summary = {
            "generated_at": now().isoformat(timespec="seconds"),
            "total": int(len(df)),
            "by_status": {k: int(v) for k, v in df["status"].value_counts().items()},
            "by_category": {k: int(v) for k, v in df["category"].value_counts().items()},
            "overdue_open": int(df[df["status"].isin(OPEN_STATUSES)]["overdue"].sum()),
        }
        st.download_button("⬇️ Summary report (JSON)", json.dumps(summary, indent=2), "civiceye_summary.json",
                           "application/json")
        st.json(summary)

    with tabs[5]:
        fb = feedback_df()
        if fb.empty:
            st.info("No feedback or contact messages yet.")
        else:
            rated = fb["rating"].dropna()
            c = st.columns(3)
            c[0].metric("Messages", len(fb))
            c[1].metric("New", int((fb["status"] == "New").sum()))
            c[2].metric("Avg site rating", f"{rated.mean():.1f} ⭐" if len(rated) else "-")
            for f in fb.head(30).itertuples():
                with st.container(border=True):
                    st.markdown(f"**{f.kind}** · {'⭐' * int(f.rating) if pd.notna(f.rating) else ''} · "
                                f"<span class='small-muted'>{str(f.created_at)[:16]} · {f.name or 'Guest'} · "
                                f"{f.email or ''}</span>", unsafe_allow_html=True)
                    st.write(f.message)
                    c1, c2 = st.columns([1, 3])
                    c1.markdown(f"Status: **{f.status}**")
                    if f.status != "Done" and c2.button("✅ Mark as done", key=f"fbdone_{f.id}"):
                        set_feedback_status(f.id, "Done")
                        st.rerun()
            st.download_button("⬇️ Download all feedback (CSV)", fb.to_csv(index=False), "civiceye_feedback.csv",
                               "text/csv")

    with tabs[6]:
        st.markdown("Control the whole website from here. Changes apply instantly for everyone.")
        with st.form("site_settings"):
            ann = st.text_area("📢 Announcement banner (shown on top for everyone; leave empty to hide)",
                               value=get_setting("announcement", ""), max_chars=300)
            c1, c2, c3 = st.columns(3)
            allow_signup = c1.toggle("New signups allowed", value=setting_on("allow_signup"))
            allow_reports = c2.toggle("Citizens can submit reports", value=setting_on("allow_reports"))
            maint = c3.toggle("🛠️ Maintenance mode (only admin can use the site)",
                              value=setting_on("maintenance", default=False))
            st.markdown("**📞 Contact details shown in the footer & Contact page**")
            c1, c2 = st.columns(2)
            cem = c1.text_input("Contact email", value=get_setting("contact_email", get_secret("SMTP_EMAIL", "") or ""))
            cph = c2.text_input("Contact phone", value=get_setting("contact_phone", ""))
            cad = st.text_input("Office address", value=get_setting("contact_address", ""))
            surl = st.text_input("🌐 Website link (used in share buttons)", value=get_setting("site_url", ""),
                                 placeholder="https://civiceye-karan.streamlit.app")
            if st.form_submit_button("💾 Save site settings", type="primary"):
                set_setting("announcement", ann.strip())
                set_setting("allow_signup", int(allow_signup))
                set_setting("allow_reports", int(allow_reports))
                set_setting("maintenance", int(maint))
                set_setting("contact_email", cem.strip())
                set_setting("contact_phone", cph.strip())
                set_setting("contact_address", cad.strip())
                set_setting("site_url", surl.strip())
                st.session_state.flash = "✅ Site settings saved."
                st.rerun()


# ----------------------------------------------------------------------------
# PAGE: ABOUT
# ----------------------------------------------------------------------------
def page_about():
    st.title(t("about"))
    st.markdown(f"""
**{APP_NAME}** is a crowdsourced civic issue reporting platform built as a final-year BTech project.

**Key features**
- 🔐 Secure login / signup (PBKDF2 password hashing), **forgot password with OTP**
- 🛡️ **Role-based access**: guests can view & track, citizens can report, only the admin controls the site
  (users block/unblock, announcements, maintenance mode, signup/report on-off)
- 📞 Contact page, 💬 feedback form, 🍪 cookie notice & privacy policy, ❓ searchable Help/FAQ, site footer
- 📣 Share complaints on WhatsApp / X / Email + direct link (`?id=TRACKING-ID`)
- 👤 Edit profile, change password, delete my account, last-login info
- 🛡️ Login lock after 5 wrong passwords, 🤖 maths captcha against spam bots, 🔠 text-size (accessibility)
- ✉️ **Email / SMS OTP verification** at signup (6-digit OTP, 10-min expiry, 5 attempts, resend timer)
- 🆔 Unique **Tracking ID** for every complaint (e.g. CE-261201-0019) + live tracking page
- 📤 **Auto-forward to authority**: complaint + photo emailed to the department, ready letter for CPGRAMS
- 🚨 Rash driving / traffic violation & open manhole reports, 112 emergency prompt, vehicle number privacy
- 🔴 **Real-time** live dashboard, live feed & pop-up alerts (auto-refresh every few seconds)
- 🌗 **Day / Night mode** (auto by Indian time, or manual)
- 📸 Photo upload with auto-compression and **GPS extraction from photo EXIF**
- 🖱️ Click-on-map location picker, auto **zone** detection
- 🤖 Smart **auto-categorisation** + **urgency detection** from text
- 🔁 **Duplicate detection** using Haversine distance (same category within {DUPLICATE_RADIUS_M} m)
- 🏛️ Auto **department assignment** with **SLA** tracking and overdue alerts
- 📊 **Priority score** = severity + upvotes + age + urgency
- 🗺️ Interactive map, **hotspot heatmap**, "issues near me" search
- 👍 Upvotes (one per user), 💬 comments, 📜 status timeline, before/after photos
- 🔔 In-app notifications to reporter & supporters on every status change
- ⭐ Citizen satisfaction rating after resolution
- 🏆 Gamification: points, badges, leaderboard
- 📈 Analytics: trends, backlog, department scorecard, zone stats, SLA compliance
- 🛠️ Admin: priority queue, bulk update, user roles, CSV/JSON export
- 🚫 Spam protection (max {MAX_REPORTS_PER_HOUR} reports/hour), anonymous reporting
- 🌐 English / हिंदी interface

**Tech stack:** Python · Streamlit · SQLite · Pandas · PyDeck · Folium · Pillow
""")


# ----------------------------------------------------------------------------
# PAGE: CONTACT & FEEDBACK
# ----------------------------------------------------------------------------
def contact_details():
    return (get_setting("contact_email", "") or get_secret("SMTP_EMAIL", "") or "",
            get_setting("contact_phone", ""), get_setting("contact_address", ""))


def page_contact():
    st.title(t("contact"))
    email, phone, address = contact_details()
    c1, c2 = st.columns([2, 3])
    with c1:
        st.subheader("📞 Contact us")
        if email:
            st.markdown(f"📧 **Email:** {email}")
        if phone:
            st.markdown(f"📱 **Phone:** {phone}")
        if address:
            st.markdown(f"🏢 **Address:** {address}")
        if not (email or phone or address):
            st.caption("Contact details will be added by the admin soon. Meanwhile, use the form →")
        st.markdown(f"🚨 **Emergency:** dial **{EMERGENCY_NUMBER}** (Police / Fire / Ambulance)")
        st.caption("Civic complaint register karne ke liye **Report Issue** page use karo — "
                   "is form se complaint register nahi hoti.")
    with c2:
        st.subheader("💬 Send us feedback / message")
        user = st.session_state.user
        if st.session_state.get("fb_sent"):
            st.success("✅ Thank you! Your message has reached the admin team.")
            if st.button("Send another message"):
                st.session_state.fb_sent = False
                st.rerun()
            return
        with st.form("feedback_form"):
            name = st.text_input("Your name", value=(user or {}).get("full_name", "") or "")
            em = st.text_input("Your email (for reply)", value=(user or {}).get("email", "") or "")
            kind = st.selectbox("Type", ["💡 Suggestion", "🐞 Problem with website", "⭐ General feedback",
                                         "🤝 Contact / Partnership", "❓ Question"])
            rating = st.slider("How would you rate CivicEye?", 1, 5, 5)
            msg = st.text_area("Message *", max_chars=1500)
            cap = captcha("feedback") if not user else None
            if st.form_submit_button("📨 Send", type="primary"):
                uid = user["id"] if user else None
                if len(msg.strip()) < 5:
                    st.error("Please write at least a few words.")
                elif cap and not captcha_ok("feedback", *cap):
                    st.error("🤖 Security check answer is wrong. Please try the new question.")
                elif em.strip() and not valid_email(em):
                    st.error("Please enter a valid email or leave it empty.")
                elif recent_feedback_count(uid) >= 3:
                    st.error("You have sent several messages recently. Please wait a few minutes.")
                else:
                    add_feedback(uid, name.strip(), em.strip(), kind, rating, msg.strip())
                    if email and email_configured():
                        send_email(email, f"[{APP_NAME}] New {kind} from {name or 'a visitor'}",
                                   f"{msg.strip()}\n\nRating: {rating}/5\nFrom: {name} <{em}>")
                    st.session_state.fb_sent = True
                    st.rerun()


# ----------------------------------------------------------------------------
# PAGE: HELP & FAQ
# ----------------------------------------------------------------------------
FAQ = [
    ("Complaint kaise karein? / How do I report a problem?",
     "Sign up karo, email/SMS OTP se verify karo, phir **Report Issue** page pe photo, description aur location "
     "daal ke submit karo. Aapko turant ek **Tracking ID** milegi."),
    ("Tracking ID kya hai?",
     "Har complaint ka unique number, jaise **CE-261201-0019**. **Track Issue** page pe ise daal ke live status "
     "dekh sakte ho. Share link se koi bhi seedha aapki complaint khol sakta hai."),
    ("Kya meri complaint sarkar tak pahunchti hai?",
     "Haan. Complaint photo ke saath concerned department ko email hoti hai, aur CPGRAMS jaise sarkari portal ke "
     "liye ek ready complaint letter milta hai jise copy karke wahan submit kar sakte ho."),
    ("Complaint kitne din mein solve hogi?",
     "Har category ka ek target time (SLA) hai, jaise garbage 2 din, pothole 7 din. Time nikal jaye to complaint "
     "**Overdue** dikhti hai aur admin ki priority list mein upar aa jaati hai."),
    ("Upvote karne se kya hota hai?",
     "Upvote batata hai ki problem aur logon ko bhi pareshan kar rahi hai. Zyada upvotes = zyada priority."),
    ("Meri personal details kaun dekh sakta hai?",
     "Aapka email aur phone kabhi public nahi hote. Anonymous option chunne pe naam bhi chhup jaata hai. "
     "Traffic violation ki photo aur vehicle number sirf authorities ko dikhte hain."),
    ("Emergency ho to kya karein?",
     f"Kisi ki jaan ko khatra ho (accident, open manhole, live wire) to pehle **{EMERGENCY_NUMBER}** pe call karo. "
     f"{APP_NAME} emergency service nahi hai."),
    ("Password bhool gaya, kya karun?",
     "Sidebar mein **Forgot?** tab kholo, username/email daalo, OTP aayega, phir naya password set karo."),
    ("Account lock kyun ho gaya?",
     "5 baar galat password dalne pe suraksha ke liye account 10 minute ke liye lock ho jaata hai. "
     "10 minute baad try karo ya password reset karo."),
    ("Points aur badges kaise milte hain?",
     f"Report karne pe +{POINTS['report']}, complaint solve hone pe +{POINTS['issue_resolved']}, comment pe "
     f"+{POINTS['comment']}. Points se badge milte hain: Newcomer → Spotter → Civic Hero → City Champion."),
]


def page_faq():
    st.title(t("faq"))
    q = st.text_input("🔍 Search help", placeholder="e.g. tracking, password, emergency")
    shown = 0
    for question, answer in FAQ:
        if q and q.lower() not in (question + answer).lower():
            continue
        shown += 1
        with st.expander(f"❓ {question}"):
            st.markdown(answer)
    if not shown:
        st.info("No matching question. Please ask us from the **Contact & Feedback** page.")
    if st.button("📞 Still need help? Contact us"):
        go("contact")


# ----------------------------------------------------------------------------
# PAGE: PRIVACY & COOKIES
# ----------------------------------------------------------------------------
def page_privacy():
    st.title(t("privacy"))
    email, _, _ = contact_details()
    st.markdown(f"""
#### 🍪 Cookies
{APP_NAME} uses only **essential cookies / session storage** that are needed for the site to work:
- keeping you **logged in** during your visit,
- remembering your **language** and **Day/Night** choice,
- **security** (protection against fake form submissions).

We do **not** use advertising or third-party tracking cookies. The basemap tiles are loaded from the map provider.

#### 🔒 What data we collect
- **Account:** name, username, email, mobile number (for OTP verification) and a *hashed* password
  (we never store your real password).
- **Complaints:** title, description, photo, location and (for traffic violations) vehicle number.

#### 👀 Who can see it
- Complaint title, description, location and status are **public**, so others can support (upvote) them.
- Your name is hidden if you choose **anonymous**. Your email / phone are **never shown publicly**.
- Traffic-violation photos and vehicle numbers are visible **only to you and the authorities**.
- Complaints are forwarded to the concerned **government department** to get them fixed.

#### 🗑️ Your choices
You can ask the admin to delete your account any time{f" by writing to **{email}**" if email else " from the Contact page"}.

<span class="small-muted">Final-year BTech project · last updated {now():%B %Y}</span>
""", unsafe_allow_html=True)


# ----------------------------------------------------------------------------
# COOKIE NOTICE + FOOTER (every page)
# ----------------------------------------------------------------------------
def cookie_banner():
    if st.session_state.get("cookies_ok"):
        return
    with st.container(border=True):
        c1, c2, c3 = st.columns([6, 1.3, 1.3])
        c1.markdown("🍪 **We use essential cookies** to keep you logged in and remember your settings. "
                    "No ads, no tracking.")
        if c2.button("Accept", key="cookie_ok", type="primary"):
            st.session_state.cookies_ok = True
            st.rerun()
        if c3.button("Read more", key="cookie_more"):
            st.session_state.cookies_ok = True
            go("privacy")


def footer():
    email, phone, address = contact_details()
    st.markdown('<div class="footer"></div>', unsafe_allow_html=True)
    c1, c2, c3, c4 = st.columns([2.2, 1.3, 1.3, 1.6])
    with c1:
        st.markdown(f"**🏙️ {APP_NAME}**  \n{TAGLINE}  \n"
                    f"<span class='small-muted'>A citizen-powered platform to report and track civic problems."
                    f"</span>", unsafe_allow_html=True)
    with c2:
        st.markdown("**Quick links**")
        if st.button("📢 Report a problem", key="ft_report"):
            go("report" if st.session_state.user else "home")
        if st.button("🔎 Track complaint", key="ft_track"):
            go("track")
    with c3:
        st.markdown("**Help**")
        if st.button("❓ Help & FAQ", key="ft_faq"):
            go("faq")
        if st.button("📞 Contact us", key="ft_contact"):
            go("contact")
        if st.button("💬 Feedback", key="ft_feedback"):
            go("contact")
        if st.button("🍪 Privacy & Cookies", key="ft_privacy"):
            go("privacy")
    with c4:
        st.markdown("**Get in touch**")
        lines = []
        if email:
            lines.append(f"📧 {email}")
        if phone:
            lines.append(f"📱 {phone}")
        if address:
            lines.append(f"🏢 {address}")
        lines.append(f"🚨 Emergency: **{EMERGENCY_NUMBER}**")
        st.markdown("  \n".join(lines))
    st.markdown(f"<div class='small-muted' style='text-align:center;margin-top:.8rem'>© {now():%Y} {APP_NAME} · "
                f"Made in India 🇮🇳 · Final-year BTech project · Essential cookies only</div>",
                unsafe_allow_html=True)


{"home": page_home, "report": page_report, "map": page_map, "issues": page_issues, "track": page_track,
 "analytics": page_analytics, "leaderboard": page_leaderboard, "profile": page_profile, "admin": page_admin,
 "about": page_about, "contact": page_contact, "privacy": page_privacy, "faq": page_faq}[page]()

footer()
cookie_banner()
