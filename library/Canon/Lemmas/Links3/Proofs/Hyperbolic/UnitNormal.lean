/-
Unit normal vectors of oriented planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Published3.Hyperbolic.PlaneNormal

/-!
# Unit normal vectors of oriented planes

`Hyperbolic.Wall.normalVector` is the vector of Minkowski space that the proofs attach to an
oriented plane of hyperbolic 3-space.  It is the official unit normal vector of the plane.

## Main results

* `Published3.Links.OrientedPlane.normal_planeEquiv`
-/

namespace Published3.Links.OrientedPlane

/-- **Unit normal vectors.**  The vector of an oriented plane is its official unit normal vector. -/
theorem normal_planeEquiv (u : _root_.Hyperbolic.Wall) : (planeEquiv u).normal = u.normalVector :=
  rfl

end Published3.Links.OrientedPlane
