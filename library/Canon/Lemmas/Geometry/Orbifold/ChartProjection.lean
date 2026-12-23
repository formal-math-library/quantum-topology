/-
Charts of topological orbifolds as maps with the orbits as fibres.
-/
import Canon.Lemmas.Geometry.Orbifold.TopologicalAtlas

/-!
# The projection of a chart

A chart of an orbifold identifies an open set `U` with the quotient of an open set `Ũ` of `ℝⁿ` by a
finite group `Γ`.  It is often given by the map from `Ũ` onto `U` instead: a continuous open map
whose fibres are the orbits of `Γ`.

## Main results

* `TopologicalOrbifold.Chart.exists_proj_eq_iff`
-/

open TopologicalSpace

universe u

namespace TopologicalOrbifold.Chart

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- **Charts are maps with the orbits as fibres.**  A map `p` from `Ũ` to the space is the
projection of a chart with the open set `U` and the group `Γ` exactly when it is continuous and
open, has the image `U` and takes two points to one point if and only if they lie in one orbit. -/
theorem exists_proj_eq_iff (U : Opens X) (Γ : Type) [Group Γ] [Finite Γ]
    (cover : Opens (EuclideanSpace ℝ (Fin n))) [MulAction Γ cover] [ContinuousConstSMul Γ cover]
    (p : cover → X) :
    (∃ φ : U ≃ₜ MulAction.orbitRel.Quotient Γ cover, (Chart.mk U Γ cover φ).proj = p) ↔
      Continuous p ∧ IsOpenMap p ∧ Set.range p = U ∧ ∀ x y, p x = p y ↔ ∃ γ : Γ, γ • x = y := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨continuous_subtype_val.comp (φ.symm.continuous.comp continuous_quotient_mk'),
      U.isOpen.isOpenMap_subtype_val.comp (φ.symm.isOpenMap.comp
        (isOpenMap_quotient_mk'_mul (Γ := Γ))), Set.ext fun z => ?_, fun x y => ?_⟩
    · constructor
      · rintro ⟨x, rfl⟩
        exact (φ.symm (Quotient.mk _ x)).2
      · intro hz
        obtain ⟨x, hx⟩ := Quotient.exists_rep (φ ⟨z, hz⟩)
        exact ⟨x, congrArg Subtype.val (φ.symm_apply_eq.2 hx)⟩
    · constructor
      · intro h
        exact Quotient.exact (φ.symm.injective (Subtype.ext h)).symm
      · rintro ⟨γ, rfl⟩
        exact congrArg (fun q => (φ.symm q : X)) (Quotient.sound ⟨γ⁻¹, inv_smul_smul γ x⟩)
  · rintro ⟨hc, ho, hr, hf⟩
    exact ⟨(ofProj U Γ cover p hc ho hr hf).φ, rfl⟩

end TopologicalOrbifold.Chart
