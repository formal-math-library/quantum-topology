import Canon.Export.CGP.TwistWall
import Canon.Other.Proofs.Manifold.Surgery.FullTwist

/-!
# The twist wall and the full twists inside it

The vertical cylinder around the unit disc of the horizontal plane, and the full twists of space
inside it, are defined twice in the library. The two cylinders are the same set, and the two twists
are the same map of space.

## Main results

* `twistWall_eq`: the two cylinders are equal.
* `fullTwist_eq_wallTwist`: the two families of full twists are equal.
-/

namespace Published.Links.TwistWall

/-- `Canon.twistWall` and `Export.twistWall` are the same subset of space. -/
theorem twistWall_eq : Canon.twistWall = Export.twistWall :=
  rfl

/-- The full twists `Canon.fullTwist` inside the wall are the twists `Export.wallTwist`, for every
number of turns and at every point of space. -/
theorem fullTwist_eq_wallTwist (k : ℤ) : Canon.fullTwist k = Export.wallTwist k :=
  rfl

end Published.Links.TwistWall
