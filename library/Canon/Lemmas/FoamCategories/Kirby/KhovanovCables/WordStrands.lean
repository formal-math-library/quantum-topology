/-
The strands of planar words of cups, caps and crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# Strands of planar words

Between two pieces of a planar word its strands stand side by side: these are the places of the
word, each given by its level and its number from the left.  A piece joins the places below and
above it by strands; a crossing does so in two ways, according to its smoothing.

## Main definitions

* `FoamCat.PlanarPiece.partner`: the strands of a piece.
* `FoamCat.IsPlace`: the places of a word.
* `FoamCat.IsStrand`: the strands between places in a smoothing of all crossings.
-/

namespace FoamCat

namespace PlanarPiece

/-- The strands of a piece that turns back at the places `i` and `i + 1` of its side `s`. -/
def turnPartner (s : Bool) (i : ℕ) (e : Bool × ℕ) : Bool × ℕ :=
  if e.1 = s then
    if e.2 = i then (s, i + 1) else if e.2 = i + 1 then (s, i)
    else (!s, if e.2 < i then e.2 else e.2 - 2)
  else (s, if e.2 < i then e.2 else e.2 + 2)

/-- **The strands of a piece**, whose crossing, if it is one, has the smoothing `b`: the other end
of the strand that ends at `e`.  The end `(false, x)` is the place `x` below and `(true, x)` the
place `x` above. -/
def partner (b : Bool) : PlanarPiece → Bool × ℕ → Bool × ℕ
  | cup i, e => turnPartner true i e
  | cap i, e => turnPartner false i e
  | cross i o, e =>
    if b = o ∧ e.2 = i then (e.1, i + 1) else if b = o ∧ e.2 = i + 1 then (e.1, i) else (!e.1, e.2)

end PlanarPiece

/-- The place of a word, given by its level and its number from the left, at an end of its piece
number `l`. -/
def wordEndPlace (l : ℕ) (e : Bool × ℕ) : ℕ × ℕ := (l + e.1.toNat, e.2)

/-- The word, with `n` strands below, has this place. -/
def IsPlace (n : ℕ) (w : List PlanarPiece) (s : ℕ × ℕ) : Prop :=
  s.1 ≤ w.length ∧ s.2 < wordAfter n (w.take s.1)

/-- Two places of a word are the ends of a strand of one piece, when the crossing that is the piece
number `l` has the smoothing `σ l`. -/
def IsStrand (n : ℕ) (w : List PlanarPiece) (σ : ℕ → Bool) (s t : ℕ × ℕ) : Prop :=
  IsPlace n w s ∧ ∃ l q e, w[l]? = some q ∧ s = wordEndPlace l e ∧
    t = wordEndPlace l (q.partner (σ l) e)

end FoamCat
