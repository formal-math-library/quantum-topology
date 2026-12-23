import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Links2.Proofs.Casson.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Published2.ClosedManifold.Sphere

/-!
# The standard sphere as an oriented homology sphere

The oriented homology sphere on which the surgeries of the proofs on Casson's invariant start is the
official unit sphere of `ℝ⁴` with its standard orientation.

## Main result

* `Published2.Links.CassonSphere.coe_equiv_sphere`.
-/

namespace Published2.Links.CassonSphere

open BordismB

/-- The standard sphere among the oriented homology spheres of the proofs is the official closed
oriented manifold `S³`. -/
theorem coe_equiv_sphere : (equiv Canon.OrientedHomologySphere.sphere : ClosedOrientedManifold 3) =
    Published2.ClosedManifold.sphere 3 :=
  congrArg (fun o => (⟨Canon.SphereThree, o⟩ : ClosedOrientedManifold 3))
    (Manifold.Orientation.otherEquiv.injective (Manifold.toOther_sphereOrientation 3).symm)

end Published2.Links.CassonSphere
