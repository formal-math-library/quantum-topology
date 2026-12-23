import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.DefectArea
import Canon.Lemmas.Links3.Hyperbolic.Triangle

/-!
# The area of a triangle in hyperbolic space

The proofs measure the triangle with three given vertices in hyperbolic space by a number that they
compute from the hyperbolic cosines of the distances of the vertices.  It is the official area, the
angle defect of the triangle.

* `Published3.Links.TriangleArea.triangleDefect_eq_area`: the two numbers agree.
-/

open Hyperbolic Real

namespace Published3.Links.TriangleArea

/-- **The area of a hyperbolic triangle.**  For any three points of hyperbolic space, also for three
points on a line, the defect of the proofs is the official area of the triangle with these
vertices. -/
theorem triangleDefect_eq_area (p q r : UpperHalfSpace) :
    LowDimensionalTopology.HyperbolicTriangle.triangleDefect p q r =
      HyperbolicTriangle.area (dist q r) (dist p r) (dist p q) := by
  have h1 : |dist q r - dist p r| ≤ dist p q := by
    rw [dist_comm p q]
    exact abs_dist_sub_le q p r
  have h2 : dist p q ≤ dist q r + dist p r := by
    rw [add_comm, dist_comm q r]
    exact dist_triangle p r q
  rw [HyperbolicTriangle.area_eq h1 h2, HyperbolicTriangle.gramDet_eq]
  rfl

end Published3.Links.TriangleArea
