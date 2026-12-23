/-
The angles of a hyperbolic triangle, from the sides and from their hyperbolic cosines.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Defect
import Canon.Published3.Hyperbolic.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The angles of a hyperbolic triangle

`LowDimensionalTopology.HyperbolicTriangle.angle` takes the hyperbolic cosines of the sides, the one opposite
the angle first. The official `Published3.HyperbolicTriangle.angle` takes the sides themselves, the
one opposite the angle last. They give the same angle.

## Main results

* `Published3.Links.TriangleAngle.angle_cosh`
-/

namespace Published3.Links.TriangleAngle

open Real

/-- **The angle opposite the side `x`** of a hyperbolic triangle with the sides `x`, `y`, `z`. -/
theorem angle_cosh (x : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    LowDimensionalTopology.HyperbolicTriangle.angle (cosh x) (cosh y) (cosh z) =
      HyperbolicTriangle.angle y z x := by
  have h {t : ℝ} (ht : 0 ≤ t) : √(cosh t ^ 2 - 1) = sinh t := by
    rw [cosh_sq, add_sub_cancel_right, sqrt_sq (sinh_nonneg_iff.2 ht)]
  rw [LowDimensionalTopology.HyperbolicTriangle.angle, HyperbolicTriangle.angle, h hy, h hz]

end Published3.Links.TriangleAngle
