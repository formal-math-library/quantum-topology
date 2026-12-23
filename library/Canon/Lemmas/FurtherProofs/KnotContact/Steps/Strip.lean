/-
Strips between two chords, and their names near a time at which chords are born or die.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily

/-!
# Strips

## Main definitions

* `KnotContact.LinkDisc.IsStrip D x y`: the disc is a strip from `x` to `y`.
-/

noncomputable section

namespace KnotContact

/-- The disc has one finite puncture, a negative one, and goes from the chord `x` to the chord `y`. -/
def LinkDisc.IsStrip {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) (x y : LinkChord K p) : Prop :=
  D.top = x ∧ D.arity = 1 ∧ ∀ i, D.chord i = y ∧ D.isPositive i = false

end KnotContact

end
