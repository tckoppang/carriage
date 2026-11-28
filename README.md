# Carriage

*A prose-first Markdown editor for the terminal.*

![Carriage title graphic](assets/carriage-title.png)

> **Carriage is beta software.** It has received extensive development testing, but it has not yet received the breadth of real-world use expected of a mature text editor. Keep important work backed up or under version control, and do not rely on Carriage as the only copy of a document.

![Carriage editing a Markdown document in a terminal](assets/carriage-screenshot.png)

Carriage is built around writing documents rather than editing source code. It gives ordinary prose a focused, configurable writing area, keeps Markdown structure out of the way where practical, and leaves the file on disk as ordinary, portable Markdown.

The goal is not to hide Markdown or replace it with a proprietary document format. Carriage is intended to make Markdown feel more like a writing environment while preserving the advantages of plain text.

## Quick start

Carriage requires Python 3.10 or newer. Clone the repository, create a virtual environment, install the audited dependency range, and run the application:

```bash
git clone https://github.com/tckoppang/carriage.git
cd carriage
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python carriage.py
```

Open a document by passing its path:

```bash
python carriage.py document.md
```

See [Installation](#installation) for command-line options, optional tools, and instructions for creating a permanent `carriage` command.

## Writing first

Ordinary paragraphs soft-wrap visually at the configured prose width without inserting line breaks into the Markdown source. On wide terminals, the prose area is centered. ATX heading and list markers can hang into the left margin, and blockquotes use a display-only gutter so the prose itself remains aligned.

Markdown hard line breaks made with two trailing spaces can display a visible `↵` marker. The marker exists only in the editor and is never written to the file.

Carriage takes a deliberately conservative approach to Markdown. It reflows text only when it can positively identify a supported Markdown block or safe plain prose. Anything ambiguous, extension-like, or structurally unfamiliar is treated as opaque source and preserved rather than guessed at.

## Markdown stays Markdown

There is no Carriage document format. A file written in Carriage can be opened in another text editor, tracked in Git, processed with Pandoc, or moved into another Markdown workflow.

Carriage may actively reformat:

- ordinary prose paragraphs
- simple flat ordered and unordered lists
- simple single-level blockquotes

Carriage preserves structures whose layout or meaning should not be guessed, including fenced or indented code, YAML front matter, raw block HTML, reference definitions, display math, Markdown line blocks, directive or container syntax, GFM alerts and task lists, alternate list markers, unsupported table forms, and other unfamiliar or ambiguous Markdown.

Input is read as UTF-8. CRLF and CR line endings are normalized to LF.

## Convert for Carriage

**Edit > Convert for Carriage** normalizes valid Markdown where Carriage can do so safely. It can:

- convert supported Setext headings to ATX headings
- join supported hard-wrapped prose into logical source lines
- renumber straightforward ordered lists from their existing first number
- convert straightforward underscore emphasis to Carriage's preferred asterisk form
- recognize supported pipe tables and prose footnotes as Carriage objects

Conversion follows the same positive-recognition rule as normal editing and hard-wrapped export. If Carriage cannot positively identify a block as supported structure or safe plain prose, its source is preserved as opaque text rather than reflowed. This protects unsupported forms such as one-column or headerless pipe-table runs, Pandoc grid and simple tables, display math, line blocks, fenced or directive-style containers, alerts, task lists, definition lists, and other extension-like syntax.

## Tables

Supported pipe tables become first-class editing objects.

In the prose view, a table is folded into a compact reference such as:

```text
[[Table 1: Movement Rates]]
```

Press `Tab` on the reference to open the table editor. Press `Enter` at its visible right edge to start a new line beneath the table. The basic editor can create tables with 2 to 6 columns and 1 to 60 data rows. Existing and imported tables with up to six columns can be edited regardless of row count. The editor supports an optional title, headers, row and column commands, cell navigation, and visually wrapped cell contents. Existing Markdown column alignment is preserved, but alignment is not yet editable in the basic table editor.

Imported tables wider than six columns are preserved as Markdown and participate in saving and recovery, but they cannot be opened in the basic table editor. Headerless-looking pipe tables can use a blank header row and remain fully editable.

On disk, every table remains an ordinary Markdown pipe table. Optional titles use Pandoc table captions.

## Footnotes

Carriage provides first-class support for prose-only Pandoc-style Markdown footnotes.

Inline references display as sequential numbers such as `[1]` and `[2]`, while supported single- and multi-paragraph definitions fold out of the main prose view. Press `Tab` at a reference or folded definition to open the multiline footnote editor. Blank lines separate paragraphs. Press `Enter` at the visible right edge of a folded definition to start a new line beneath it.

Adjacent references remain separate atomic objects. Footnotes containing structural blocks such as lists, blockquotes, code, raw HTML, reference definitions, thematic breaks, or tables remain ordinary Markdown source. The footnote editor applies the same prose-only rule when saving, so Carriage does not create a folded footnote it would refuse to fold when reopened.

## Undo and redo

Undo and redo operate across the document, not only the visible prose. Prose changes, table edits, footnote edits, object insertion and deletion, conversion, and the associated object state participate in one chronological undo history.

## Find and replace

Press `Ctrl+F` or choose **Edit > Find / Replace** to open the one-line search interface in the status-bar position. Search is literal, begins at the cursor, wraps around the document, and uses a single-line selection as the initial search term when available.

Enter or Down moves to the next match; Up moves to the previous match. Tab switches to replacement. In Replace mode, Enter replaces the current occurrence and advances, while `Alt+A` replaces all matches as one undoable document change. `Alt+C` toggles case-sensitive matching and `Alt+W` toggles whole-word matching. Esc returns to the document. Regular-expression search is intentionally not included.

Find / Replace searches ordinary visible document text. Folded table and footnote placeholder lines and their hidden contents are excluded from search. Structurally complex footnotes that remain ordinary Markdown are searched normally.

## Saving and recovery

The Markdown file changes only through explicit **Save** or **Save As**. Carriage does not silently autosave the source file.

Unsaved working state is protected separately in a private recovery journal. The journal is normally updated two seconds after editing becomes idle and at least every ten seconds during sustained editing. After an abnormal exit, Carriage offers to restore or discard recovered work.

Save and Save As use durable atomic replacement. Carriage also:

- detects when another program has changed the file on disk
- leaves an unchanged file untouched rather than replacing it unnecessarily
- preserves supported permissions, ownership, and extended attributes
- refuses unsafe atomic replacement of a file with multiple hard links
- synchronizes completed file and directory updates before reporting success

Recovery reduces the chance of losing unsaved work, but it is not a substitute for backups or version control.

## Opening files

Carriage opens one document at a time. Files larger than 8 MiB require explicit confirmation before loading. The file is decoded incrementally as UTF-8 so large input is not read through one unrestricted allocation.

For an untitled document, Save As suggests a filename from the first recognized ATX heading. The suggestion:

- uses the visible heading text rather than raw Markdown
- uses only the title before a subtitle colon
- removes emphasis, link destinations, code delimiters, HTML tags, and escapes
- neutralizes unsafe filename characters and reserved names
- shortens long titles only at a word boundary, preferring a descriptive ending

## Export

**Export > Hard-Wrapped Markdown** creates a separate Markdown copy wrapped at the configured prose width. It does not modify the working document and does not require Pandoc.

With Pandoc installed, Carriage can export to:

- PDF
- DOCX
- ODT
- standalone HTML
- custom Pandoc formats and arguments

Pandoc exports use an immutable snapshot of the document, run without blocking the editor, protect the destination from external changes, and allow only one Pandoc export at a time. Document text is sent to Pandoc explicitly as UTF-8, independent of the process locale.

## Spell checking

The default spell checker is Aspell in Markdown mode. The command is configurable.

Spell checking works on a saved file. If the document contains unsaved changes, Carriage offers to save them first. The terminal is handed to the checker, and the file is reloaded only if the checker exits successfully. After a successful reload, the cursor moves to the end of the document and the display refreshes automatically.

An appropriate Aspell dictionary must be installed for the language being checked.

## Configuration

Carriage creates and reads:

```text
$XDG_CONFIG_HOME/carriage/config.toml
```

If `XDG_CONFIG_HOME` is unset, the path is:

```text
~/.config/carriage/config.toml
```

Carriage has no Preferences dialog. Settings are read at startup and edited manually. The generated file includes:

```toml
[editor]
prose_width = 80

[interface]
scrollbar = true
statusbar = true
mouse = true
hard_break_marker = true

[tools]
pandoc = "pandoc"
spellcheck_command = ["aspell", "--mode=markdown", "check", "{file}"]
```

`prose_width` accepts values from 40 through 160. Invalid TOML or unsupported settings produce a startup warning. A bad individual setting is ignored without discarding valid neighboring settings.

Python 3.11 and newer use the standard-library TOML parser. On Python 3.10, Carriage can read the subset it writes itself; installing the optional `tomli` package enables general TOML parsing.

## Requirements

Carriage requires:

- Python 3.10 or newer
- `prompt_toolkit>=3.0.52,<3.0.54`
- a terminal at least 80 columns wide and 24 rows high for supported modal dialogs

There is no maximum supported terminal width or height. The main prose editor may remain usable below 80×24, but Carriage refuses to open modal dialogs in an undersized terminal rather than compressing them until controls disappear. Widen or enlarge the terminal and invoke the command again. A true-color terminal is not required: Carriage requests 24-bit color only when the terminal explicitly advertises it and otherwise lets prompt_toolkit choose a terminal-safe color depth. `NO_COLOR` and `PROMPT_TOOLKIT_COLOR_DEPTH` are respected.

The narrow prompt_toolkit range is intentional. Carriage relies on audited prompt_toolkit behavior for cursor geometry, scrolling, mouse handling, and unified undo.

Optional external tools provide additional features:

- **Aspell** and a dictionary package for spell checking
- **Pandoc** for PDF, DOCX, ODT, HTML, and custom export
- a PDF engine supported by Pandoc for PDF export
- on Linux, **wl-clipboard** for desktop clipboard exchange under Wayland, or **xclip**/**xsel** under X11

Linux clipboard helpers are optional. Without one, Carriage automatically uses its internal clipboard, so Cut/Copy/Paste still work within Carriage. Windows uses native clipboard support, and macOS uses the standard `pbcopy`/`pbpaste` tools.

Carriage is a terminal application. It does not require GTK, Qt, or another graphical toolkit.

## Installation

Clone or download the repository and open a terminal in its directory.

Create and activate a virtual environment:

```bash
python3 -m venv .venv
source .venv/bin/activate
```

Install the audited dependency range from the included requirements file:

```bash
python -m pip install -r requirements.txt
```

Run Carriage:

```bash
python carriage.py
```

Open a document directly:

```bash
python carriage.py document.md
```

Display command-line help or the version:

```bash
python carriage.py --help
python carriage.py --version
```

Use `--` before a filename beginning with a dash:

```bash
python carriage.py -- -draft.md
```

### Fedora packages

Fedora users on the usual Wayland desktop can install the optional external tools with DNF:

```bash
sudo dnf install aspell aspell-en pandoc-cli pandoc-pdf wl-clipboard
```

`wl-clipboard` provides `wl-copy` and `wl-paste`. On an X11 session, install `xclip` or `xsel` instead for system clipboard exchange. Clipboard helpers remain optional because Carriage falls back to its internal clipboard when none is available.

Fedora also provides `python3-prompt-toolkit`, but its installed version must fall within Carriage's audited range. Check it with:

```bash
python3 -c "import prompt_toolkit; print(prompt_toolkit.__version__)"
```

Use a virtual environment when the system package falls outside the required range.

## Create a `carriage` command

If Carriage uses its own virtual environment, add an alias to `~/.zshrc` or `~/.bashrc`, replacing `/path/to/carriage` with the actual directory:

```bash
alias carriage='/path/to/carriage/.venv/bin/python /path/to/carriage/carriage.py'
```

If the required prompt_toolkit version is installed system-wide:

```bash
alias carriage='python3 /path/to/carriage/carriage.py'
```

Then run:

```bash
carriage
carriage document.md
```

## Installing the Unix manual page (optional)

Carriage includes a [section 1 Unix manual page](man/carriage.1) for Linux and macOS. From the repository root, install it system-wide:

```sh
sudo install -d /usr/local/share/man/man1
sudo install -m 644 man/carriage.1 /usr/local/share/man/man1/carriage.1
```

Once installed, read the manual with:

```sh
man carriage
```

On Linux, you can preview the manual without installing it:

```sh
man -l man/carriage.1
```

If `man carriage` cannot find the installed page, check that `/usr/local/share/man` is included in your manual search path. The manual is optional and does not affect Carriage's operation.

## Essential controls

Press `F10` or `Ctrl+Space` to activate the menu bar. `F1` opens Carriage Help.

- `Ctrl+N` - New file.
- `Ctrl+O` - Open file.
- `Ctrl+S` or `F9` - Save.
- `Ctrl+Z` / `Ctrl+R` - Undo / redo.
- `Ctrl+F` - Find / replace.
- `Ctrl+X` / `Ctrl+C` / `Ctrl+V` - Cut / copy / paste using the desktop clipboard when available.
- `F2` / `F3` - Toggle italic / bold on selected text.
- `F4` / `F5` - Insert table / footnote.
- `F6` - Toggle Extend Selection mode; the row-boundary aliases also extend selection in this mode.
- `F7` - Spell check.
- `F8` - Renumber the numbered list at the cursor.
- `Ctrl+Left` / `Ctrl+Right` - Move by word.
- `Home` / `End` or `Alt+Left` / `Alt+Right` - Start / end of displayed row.
- `Shift+Home` / `Shift+End` or `Alt+Shift+Left` / `Alt+Shift+Right` - Select to the start / end of displayed row.
- `Ctrl+Up` / `Ctrl+Down` - Previous / next logical paragraph or Markdown block.
- `Ctrl+Shift+Up` / `Ctrl+Shift+Down` - Extend selection by paragraph or block.
- `Ctrl+Home` / `Ctrl+End` or `Alt+T` / `Alt+B` - Top / end of document.
- `Alt+Shift+T` / `Alt+Shift+B` - Extend selection to document boundaries.
- `Alt+G` - Go directly to an ATX section.
- `Alt+Up` / `Alt+Down` - Previous / next ATX section.
- `Tab` - Edit a folded table or footnote at the cursor.

Carriage exchanges plain text with the desktop system clipboard when an available platform backend is present. Windows uses native clipboard support; macOS uses `pbcopy`/`pbpaste`; Linux uses `wl-copy`/`wl-paste` from **wl-clipboard** under Wayland, or `xclip`/`xsel` under X11. Linux clipboard helpers are optional. If no system clipboard backend is available, Cut/Copy/Paste automatically fall back to Carriage's internal clipboard. Pasted CRLF or CR line endings are normalized to LF.

**Go to Section.** Press `Alt+G` or choose **Go > Go to Section** to open a temporary hierarchical list of the document's recognized ATX headings. The current section is selected initially. Type to filter by visible heading text, use Up/Down to choose a result, and press Enter to jump with that heading aligned at the top of the editor. `Alt+Up` and `Alt+Down` remain available for moving directly to the previous or next section.

Paragraph navigation follows logical Markdown blocks, not displayed rows: Up returns to the current block start before moving to the previous one; Down moves to the next block start. Blank lines are skipped, and supported list items, headings and folded objects are stops. The new navigation keys also work in F6 Extend Selection mode. Alt+T/B provides a compact-keyboard alternative to Ctrl+Home/End, avoiding the common Ctrl+Alt+arrow workspace shortcuts. Terminal or desktop bindings may still intercept modified keys.

## Documentation

- [Unix manual page](man/carriage.1) provides a command and usage reference, available as `man carriage` after installation.
- [Carriage Help](CARRIAGE_HELP.md) mirrors the practical built-in help.
- [Markdown Reference](MARKDOWN_REFERENCE.md) mirrors the built-in Markdown syntax reference.
- [Configuration Reference](CONFIGURATION.md) documents every current configuration setting.
- [Features To-Do List](to-do_list_for_carriage.md) tracks planned refinements and lower-priority possibilities.
- [Keyboard Cheat Sheet](carriage_keyboard_cheat_sheet.pdf) is a printable one-page PDF.

## Design philosophy

Carriage is deliberately not a full Markdown IDE. It is a writing tool built around a narrower idea: make ordinary Markdown prose comfortable to write in a terminal while keeping the document portable, predictable, and understandable outside the application.

Where Carriage understands the structure, it can provide a better writing interface for it. Where it does not, it preserves the Markdown rather than guessing.

**The file belongs to the writer, not the editor.**

## License

Carriage is licensed under the MIT License. See [LICENSE](LICENSE) for details.
