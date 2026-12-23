/-
The orientation of the tangent spaces of spheres.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation

/-!
# The orientation of the tangent spaces of a sphere

The proofs orient the tangent space of the unit sphere of `ℝⁿ⁺¹` at a point by
`Canon.sphereTangentOrientation`: a frame is positive when the outward normal followed by its image
is positive in `ℝⁿ⁺¹`.  The official orientation of the sphere is the field of orientations
`Manifold.sphereOrientation n`.

## Main results

* `Published2.Links.ManifoldOrientation.sphereTangentOrientation_eq`: the two agree at every point.
-/

open scoped Manifold

namespace Published2.Links.ManifoldOrientation

/-- At every point of the unit sphere, in every dimension, the orientation of the tangent space by
the outward normal first is the value of the official orientation of the sphere. -/
theorem sphereTangentOrientation_eq {n : ℕ} (x : Canon.UnitSphere n) :
    Canon.sphereTangentOrientation x = (Manifold.sphereOrientation n).toFun x :=
  congrArg (fun o => o.orient x) (Manifold.toOther_sphereOrientation n).symm

end Published2.Links.ManifoldOrientation
