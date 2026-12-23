/-
The three-sphere as a closed oriented manifold, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Links2.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Published2.ClosedManifold.Sphere

/-!
# The oriented three-sphere

The proofs use the unit sphere of `ℝ⁴`, with the orientation that bounds the ball, as the closed
oriented manifold `Canon.orientedSphereThree`.  Officially it is the case of dimension three of the
unit spheres `Published2.ClosedManifold.sphere`.

## Main results

* `Published2.Links.ThreeSphere.officialEquiv_orientedSphereThree`: the two agree.
-/

namespace Published2.Links.ThreeSphere

/-- The oriented three-sphere of the proofs is the official oriented sphere of dimension three, with
the same space, atlas and orientation. -/
theorem officialEquiv_orientedSphereThree :
    ClosedOrientedManifold.officialEquiv 3 Canon.orientedSphereThree =
      Published2.ClosedManifold.sphere 3 := by
  refine (Equiv.symm_apply_eq _).2 ?_
  exact congrArg (fun o => ({ carrier := Canon.SphereThree, orientation := o } :
    Canon.ClosedOrientedManifold 3)) (Manifold.toOther_sphereOrientation 3).symm

end Published2.Links.ThreeSphere
