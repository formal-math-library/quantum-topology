/-
The number of components of a diagram with one crossing smoothed.
-/
import Canon.Diagram.Basic

/-!
# The components of a diagram with one crossing smoothed

If one component of a link diagram passes twice through a crossing, the smoothing of the crossing
that respects a direction of this component splits it in two, and the other smoothing, which
reverses a part of the component, keeps it in one piece.

The count goes through the permutation of the darts of the diagram that follows an arc and then
the smoothing at the crossing, or the passage through any other crossing: it has the cycles of
the smoothed diagram, and it differs from the passage from a dart to the next by two
transpositions.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

namespace Descent

open Diagram PD Equiv

section Pairing

variable (D : PD) (c : D.Crossing)

/-- A smoothing joins the opposite darts of two darts that it joins. -/
theorem smooth_opp (s : D.State) (d : D.Dart) : D.smooth s (D.opp d) = D.opp (D.smooth s d) := by
  obtain ⟨c, i⟩ := d
  have h1 : D.isOver (c, i + 2) = D.isOver (c, i) := by
    have h := D.isOver_rot c (i + 1)
    rw [D.isOver_rot c i, Bool.not_not, add_assoc] at h
    exact h
  have key : ∀ i : ZMod 4, i + 2 + 1 = i + 1 + 2 ∧ i + 2 - 1 = i - 1 + 2 := by decide
  show (if D.isOver (c, i + 2) = s c then (c, i + 2 + 1) else (c, i + 2 - 1)) =
    D.opp (if D.isOver (c, i) = s c then (c, i + 1) else (c, i - 1))
  rw [h1]
  split_ifs
  · exact congrArg (Prod.mk c) (key i).1
  · exact congrArg (Prod.mk c) (key i).2

end Pairing

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
