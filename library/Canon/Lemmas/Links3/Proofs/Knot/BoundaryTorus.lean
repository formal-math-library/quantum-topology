import Canon.Bridge.Proofs.Knot.Tame
import Canon.Knot.Peripheral
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ZeroSurgeryHomology

/-!
# The boundary torus of a tube in the exterior and in the complement

The proofs map the boundary torus of a tube in the 3-sphere into its exterior,
`Canon.IsTube.boundaryTorusMap`; officially it is mapped into the larger complement of the core,
`Knot.IsTube.boundaryTorus`.  The two maps have the same values.
-/

namespace Published3.Links.BoundaryTorus

/-- **The boundary torus of a tube.**  Every tube `τ` of the proofs in the 3-sphere is officially a
tube of its core, and its boundary torus in the exterior, followed by the inclusion of the exterior
in the complement of the core, is the official boundary torus. -/
theorem knotExteriorToCompl_comp_boundaryTorusMap {τ : Canon.SolidTorus → Canon.SphereThree}
    (hτ : Canon.IsTube τ) :
    ∃ h : Knot.IsTube (Canon.tubeCore τ) τ,
      (Canon.knotExteriorToCompl τ).comp hτ.boundaryTorusMap = h.boundaryTorus :=
  ⟨Knot.isTube_of_isTube hτ, rfl⟩

end Published3.Links.BoundaryTorus
