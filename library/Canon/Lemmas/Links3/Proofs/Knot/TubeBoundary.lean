import Canon.Bridge.Proofs.Knot.Tame
import Canon.Other.Proofs.Knot.ExteriorMeridian
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The boundary torus of a tube, in the exterior and in the complement

`Canon.IsTube.exteriorTorusMap` is the boundary torus of a tube as a map into the exterior of the
tube, `Knot.IsTube.boundaryTorus` the boundary torus as a map into the complement of the core.  The
second is the first followed by the inclusion of the exterior in the complement.
-/

namespace Published3.Links

variable {X : Type*} [TopologicalSpace X] {τ : Canon.SolidTorus → X}

/-- **Boundary torus of a tube.** For every tube `τ` of the kind that extends to an open embedding
of `S¹ × ℂ`, which is a tube of its core in the sense of `Knot.IsTube`, the boundary torus in the
exterior, followed by the inclusion of the exterior in the complement of the core, is the boundary
torus in the complement. -/
theorem exteriorTorusMap_agreement (hτ : Canon.IsTube τ) :
    (Canon.knotExteriorToCompl τ).comp hτ.exteriorTorusMap =
      (Knot.isTube_of_isTube hτ).boundaryTorus :=
  rfl

end Published3.Links
