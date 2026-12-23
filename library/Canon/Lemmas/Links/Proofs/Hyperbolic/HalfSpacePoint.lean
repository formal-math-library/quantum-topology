import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpacePoint
import Canon.Published.Hyperbolic.HalfSpace

/-!
# Points of the upper half-space in coordinates, in two forms

The point of the upper half-space model of hyperbolic space over a given point of the bounding plane
at a given height is written in the library twice, and so is the projection to the bounding plane.
Both agree.

## Main results

* `Published.Links.HalfSpacePoint.mk'_eq_point`: the two points are equal.
* `Published.Links.HalfSpacePoint.horiz_eq_base`: the two projections are equal.
-/

namespace Published.Links.HalfSpacePoint

/-- The point `Hyperbolic.HalfSpaceModel.mk'` over `a` at the height `r > 0` is equal to
`Published.Hyperbolic.point`, in every dimension and for all coordinates. -/
theorem mk'_eq_point {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    _root_.Hyperbolic.HalfSpaceModel.mk' a r hr = Published.Hyperbolic.point a r hr :=
  rfl

/-- The horizontal coordinate `Hyperbolic.HalfSpaceModel.horiz` of a point is equal to
`Published.Hyperbolic.base`. -/
theorem horiz_eq_base {n : ℕ} (x : _root_.Hyperbolic.HalfSpaceModel n) :
    _root_.Hyperbolic.HalfSpaceModel.horiz x = Published.Hyperbolic.base x :=
  rfl

end Published.Links.HalfSpacePoint
