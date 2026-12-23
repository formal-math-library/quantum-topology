import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Published.Hyperbolic.Hyperboloid

/-!
# Coordinates of the hyperboloid on the upper half-space

The standard isometry from the upper half-space model of hyperbolic space to the hyperboloid model
sends a point to a vector with one time coordinate and several space coordinates. The whole vector
is `Published.Hyperbolic.hyperboloidPoint`, and its space coordinates are
`Hyperbolic.HalfSpaceModel.coord`. They determine the time coordinate.

## Main results

* `Published.Links.HyperboloidCoordinates.coord_apply`: the space coordinates agree.
* `Published.Links.HyperboloidCoordinates.hyperboloidPoint_eq`: the whole vector in terms of the
  space coordinates.
-/

namespace Published.Links.HyperboloidCoordinates

open Published.Hyperbolic _root_.Hyperbolic

variable {n : ℕ} (x : HalfSpaceModel n)

/-- **The space coordinates agree.** For every point `x` of the upper half-space, the vector
`Hyperbolic.HalfSpaceModel.coord x` consists of the coordinates of the point
`Published.Hyperbolic.hyperboloidPoint x` of the hyperboloid other than the first. -/
theorem coord_apply (i : Fin (n + 1)) : x.coord i = hyperboloidPoint x i.succ :=
  rfl

/-- The point `Published.Hyperbolic.hyperboloidPoint x` of the hyperboloid is the vector
`Hyperbolic.HalfSpaceModel.coord x` of space coordinates, with the time coordinate
`√(1 + |v|²)` of such a vector `v` in front. -/
theorem hyperboloidPoint_eq :
    hyperboloidPoint x = Fin.cons (HyperboloidCoord.time x.coord) fun i => x.coord i := by
  rw [HalfSpaceModel.time_coord]
  rfl

end Published.Links.HyperboloidCoordinates
