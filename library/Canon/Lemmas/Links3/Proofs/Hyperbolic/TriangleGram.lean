import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Defect
import Canon.Lemmas.Links3.Hyperbolic.Triangle

/-!
# The Gram determinant and the area of a hyperbolic triangle in the proofs

Some proofs describe a hyperbolic triangle by the hyperbolic cosines `a`, `b`, `c` of its sides.
Their Gram quantity `1 + 2 a b c - a² - b² - c²` and their angle defect are the official Gram
determinant and the official area of the triangle.
-/

namespace Published3.Links.HyperbolicTriangle

open Real

/-- The Gram quantity of the proofs is the negative Gram determinant of the vertices. -/
theorem gram_cosh (x y z : ℝ) :
    LowDimensionalTopology.HyperbolicTriangle.gram (cosh x) (cosh y) (cosh z) =
      Published3.HyperbolicTriangle.gramDet x y z := by
  rw [Published3.HyperbolicTriangle.gramDet_eq, LowDimensionalTopology.HyperbolicTriangle.gram]

/-- For lengths that satisfy the triangle inequalities the defect of the proofs is the area of the
triangle. -/
theorem defect_cosh {x y z : ℝ} (h : |x - y| ≤ z) (h' : z ≤ x + y) :
    LowDimensionalTopology.HyperbolicTriangle.defect (cosh x) (cosh y) (cosh z) =
      Published3.HyperbolicTriangle.area x y z := by
  rw [Published3.HyperbolicTriangle.area_eq h h', LowDimensionalTopology.HyperbolicTriangle.defect, gram_cosh]

end Published3.Links.HyperbolicTriangle
