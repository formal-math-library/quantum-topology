/-
Discs with two positive ends over the segment from a point to its foot on a knot.
-/
import Canon.KnotContact.LinkDisc

/-!
# Half turns

A point `p` near a knot has a short chord to its foot on the knot and one back.  For the standard
structure there are two discs with these two positive ends and no others: over the segment between
the points the covector turns from the one direction to the other, on either side of the knot.

## Main definitions

* `KnotContact.LinkDisc.HasTwoTops D c c'`: the disc has two ends, positive at `c` and at `c'`.
* `KnotContact.LinkChord.halfTurn c b`: the map over the chord `c` whose covectors have the part `b`
  across it.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The disc has two ends, both positive: the chord `c` at infinity, and `c'`. -/
def LinkDisc.HasTwoTops (D : LinkDisc K p J) (c c' : LinkChord K p) : Prop :=
  D.top = c ∧ D.arity = 1 ∧ ∀ i, D.chord i = c' ∧ D.isPositive i = true

/-- The map to the points over the segment of the chord `c` whose covectors have the part `b` across
it. -/
def LinkChord.halfTurn (c : LinkChord K p) (b : Space) (z : ℂ) : Phase :=
  (c.start.1 + (c.length / Real.pi * z.arg) • c.start.2,
    (‖b‖ * Real.sinh (c.length / Real.pi * Real.log ‖z‖)) • c.start.2 + b)

end KnotContact

end
