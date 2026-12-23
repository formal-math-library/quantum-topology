import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenUnion
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support

/-!
# Complexes on the union of two open subschemes

The restrictions of complexes of sheaves to two open subschemes that cover a scheme have the
properties that `IsOpenUnion` requires. So morphisms of complexes extend from the first subscheme to
the whole scheme if they extend from the intersection to the second subscheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U V W : Scheme.{u}}

variable {j₁ : U ⟶ X} {j₂ : V ⟶ X} {w₁ : W ⟶ U} {w₂ : W ⟶ V}
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [QuasiCompact j₁] [QuasiCompact j₂]
  (sq : IsPullback w₁ w₂ j₁ j₂) (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)

include sq h

/-- The restrictions of complexes of sheaves to two open subschemes that cover a scheme. -/
theorem isOpenUnion : IsOpenUnion (AdicComplex.extendByZeroAdjunction ℓ j₁)
    (AdicComplex.pullback ℓ j₂) (AdicComplex.pullback ℓ w₂) := by
  obtain ⟨Z₁, i₁, _, h₁⟩ := exists_isCompl_range j₁
  obtain ⟨Z₂, i₂, _, h₂⟩ := exists_isCompl_range j₂
  have r₁ := isRecollement (ℓ := ℓ) h₁
  have r₂ := isRecollement (ℓ := ℓ) h₂
  have : IsOpenImmersion w₂ := MorphismProperty.of_isPullback sq inferInstance
  have : QuasiCompact w₂ := MorphismProperty.of_isPullback sq inferInstance
  refine ⟨fun K => inferInstance, fun K => ?_, fun {K K'} f hK hf => ?_, fun {V M} f hf => ?_⟩
  · let e : AdicComplex.pullback ℓ j₂ ⋙ AdicComplex.pullback ℓ w₂ ≅
        AdicComplex.pullback ℓ j₁ ⋙ AdicComplex.pullback ℓ w₁ :=
      AdicComplex.pullbackComp ℓ w₂ j₂ ≪≫ eqToIso (congrArg _ sq.w.symm) ≪≫
        (AdicComplex.pullbackComp ℓ w₁ j₁).symm
    exact (NatIso.isIso_map_iff e ((AdicComplex.extendByZeroAdjunction ℓ j₁).counit.app K)).2 (by
      rw [Functor.comp_map]
      infer_instance)
  · refine (r₂.bijective_map ?_ K').1 (hf.trans (Functor.map_zero _ _ _).symm)
    have hi : Set.range i₂ ⊆ Set.range j₁ := by
      rintro _ ⟨x, rfl⟩
      exact (h _).resolve_right fun h => h₂.disjoint.le_bot ⟨⟨x, rfl⟩, h⟩
    refine (Functor.map_isZero (AdicComplex.pullback ℓ (IsOpenImmersion.lift j₁ i₂ hi)) hK).of_iso
      ?_
    exact ((eqToIso (congrArg _ (IsOpenImmersion.lift_fac j₁ i₂ hi).symm)).app K) ≪≫
      (AdicComplex.pullbackComp ℓ _ j₁).symm.app K
  · have h₃ : IsCompl (Set.range (pullback.snd i₁ j₂)) (Set.range w₂) := by
      have hw : Set.range w₂ = j₂ ⁻¹' Set.range j₁ := by
        refine Set.Subset.antisymm ?_ fun v hv => ?_
        · rintro _ ⟨x, rfl⟩
          exact ⟨w₁ x, by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]⟩
        · rw [← Scheme.Pullback.range_snd] at hv
          obtain ⟨y, rfl⟩ := hv
          exact ⟨sq.isoPullback.inv y, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd]⟩
      rw [Scheme.Pullback.range_snd, hw, ← h₁.compl_eq]
      exact isCompl_compl
    refine ((isRecollement (ℓ := ℓ) h₃).bijective_map ?_ M).1
      (hf.trans (Functor.map_zero _ _ _).symm)
    refine (Functor.map_isZero (AdicComplex.pullback ℓ (pullback.fst i₁ j₂))
      (r₁.isZero_obj_leftAdjoint (AdicComplex.extendByZeroAdjunction ℓ j₁) V)).of_iso ?_
    exact (AdicComplex.pullbackComp ℓ _ j₂).app _ ≪≫
      (eqToIso (congrArg _ pullback.condition.symm)).app _ ≪≫
      (AdicComplex.pullbackComp ℓ _ i₁).symm.app _

/-- Morphisms extend from an open subscheme `U` to the union of `U` and `V`, if they extend from the
intersection of `U` and `V` to `V`. -/
theorem surjective_pullback_map {K K' : AdicComplex ℓ X} (hs : Function.Surjective
    ((AdicComplex.pullback ℓ w₂).map : ((AdicComplex.pullback ℓ j₂).obj K ⟶
      (AdicComplex.pullback ℓ j₂).obj K') → _)) :
    Function.Surjective ((AdicComplex.pullback ℓ j₁).map : (K ⟶ K') → _) :=
  (isOpenUnion sq h).surjective_map hs

end ComparisonTheorems.GeometricCanonicalBasis
