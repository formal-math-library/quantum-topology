/-
Angles of the covectors of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Strands

/-!
# Covectors of thin knots

A covector across a thin knot is nearly one across the circle, so it has an angle in the plane across
the circle, measured from the direction away from the axis.

## Main definition

* `KnotContact.Thin.HasAngle θ φ p`: the angle of a covector.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Braid.ClosedBraid

/-- In the plane across the circle at the angle `θ` the covector `p` has the angle `φ`, measured from the
direction away from the axis to that of the axis. -/
def HasAngle (θ φ : ℝ) (p : Space) : Prop :=
  ∃ s > 0, ⟪cyl (1, 0) θ, p⟫ = s * Real.cos φ ∧ p 2 = s * Real.sin φ

end KnotContact.Thin

end
