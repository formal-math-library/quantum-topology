/-
The space of a cobordism of knots.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Space with a height

The product `ℝ³ × ℝ` in which the surfaces between knots and their levels lie.

## Main definitions

* `Knot.SpaceTime`: the product.
-/

namespace Knot

/-- The product `ℝ³ × ℝ` of space and height. -/
abbrev SpaceTime : Type := EuclideanSpace ℝ (Fin 3) × ℝ

end Knot
