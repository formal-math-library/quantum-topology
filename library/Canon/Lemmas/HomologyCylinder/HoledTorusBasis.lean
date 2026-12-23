/-
The fundamental group of the holed torus is free on two generators.
-/
import Canon.Lemmas.HomologyCylinder.HoledTorusModel
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# A basis of the fundamental group of the holed torus

## Main results

* `HomologyCylinder.HoledTorus.exists_freeGroupBasis`: a basis on two generators.
-/

open TopManifold Set

noncomputable section

namespace HomologyCylinder.HoledTorus

/-- The fundamental group of the holed torus at the base point is free on two generators. -/
theorem exists_freeGroupBasis :
    Nonempty (FreeGroupBasis (Fin 1 ⊕ Fin 1) (FundamentalGroup ↥holed base)) := by
  obtain ⟨γ, hγ, hrange, hx⟩ := isOfType_holed.exists_boundaryCircle base_mem
  have hb : ∀ z, ¬Surface.IsPlanarAt (γ z) := fun z => by
    have h : γ z ∈ TopManifold.boundary 2 ↥holed := hrange ▸ mem_range_self z
    rwa [isOfType_holed.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  obtain ⟨e, -⟩ := isOfType_holed.exists_mulEquiv_circleClass γ hγ hb
  exact ⟨FreeGroupBasis.ofRepr (hx ▸ e)⟩

end HomologyCylinder.HoledTorus

end
