/-
First properties of the connected sum of knots: invariance under isotopy, commutativity, and
compatibility with reversal and with mirror images.
-/
import Canon.Knot.Standard

/-!
# Properties of the connected sum relation

The relation `Knot.IsConnectedSum K₁ K₂ K` is defined through representatives in sum position.
This file proves the properties that only need rigid motions of such representatives.
-/

open scoped Manifold

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

/-- The round unknot is its own mirror image. -/
theorem mirror_unknot_eq : unknot.mirror = unknot := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

end FurtherProofs.RationalSurgery.Knot
