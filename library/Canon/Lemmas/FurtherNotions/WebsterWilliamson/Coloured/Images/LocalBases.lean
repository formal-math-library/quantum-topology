import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ImageBasis

/-!
# Bases after a localisation

A basis of the maps from the images under a functor stays a basis after a localisation, if the right
adjoint of the functor respects the localisation.

## Main results

* `FurtherNotions.WebsterWilliamson.IsImageBasis.of_unit`: for a localisation with a map `𝟭 ⟶ P`.
* `FurtherNotions.WebsterWilliamson.IsImageBasis.of_counit`: for a colocalisation with a map `P ⟶ 𝟭`.
-/

open CategoryTheory Limits

namespace FurtherNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {ι : Type}
  [Fintype ι] {M M' : ι → C} [HasBiproduct M] [HasBiproduct M'] {P Q : C ⥤ D} [P.Additive]
  [Q.Additive]

/-- A functor inverts a sum of maps, if it inverts the maps. -/
theorem isIso_map_biproduct_map {μ : ∀ i, M i ⟶ M' i} (h : ∀ i, IsIso (P.map (μ i))) :
    IsIso (P.map (biproduct.map μ)) := by
  have h₁ (M : ι → C) [HasBiproduct M] :
      ∑ i, P.map (biproduct.π M i) ≫ P.map (biproduct.ι M i) = 𝟙 _ := by
    simp_rw [← P.map_comp]
    rw [← P.map_sum, biproduct.total, P.map_id]
  refine ⟨∑ i, P.map (biproduct.π M' i) ≫ inv (P.map (μ i)) ≫ P.map (biproduct.ι M i), ?_, ?_⟩
  · rw [Preadditive.comp_sum, ← h₁ M]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← P.map_comp_assoc, biproduct.map_π, P.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [Preadditive.sum_comp, ← h₁ M']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Category.assoc, Category.assoc, ← P.map_comp, biproduct.ι_map, P.map_comp,
      IsIso.inv_hom_id_assoc]

/-- A map of additive functors is an isomorphism on a sum, if it is one on the summands. -/
theorem isIso_app_biproduct {η : P ⟶ Q} (h : ∀ i, IsIso (η.app (M i))) :
    IsIso (η.app (⨁ M)) := by
  have h₁ (P : C ⥤ D) [P.Additive] :
      ∑ i, P.map (biproduct.π M i) ≫ P.map (biproduct.ι M i) = 𝟙 _ := by
    simp_rw [← P.map_comp]
    rw [← P.map_sum, biproduct.total, P.map_id]
  refine ⟨∑ i, Q.map (biproduct.π M i) ≫ inv (η.app (M i)) ≫ P.map (biproduct.ι M i), ?_, ?_⟩
  · rw [Preadditive.comp_sum, ← h₁ P]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← η.naturality_assoc, IsIso.hom_inv_id_assoc]
  · rw [Preadditive.sum_comp, ← h₁ Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Category.assoc, Category.assoc, η.naturality, IsIso.inv_hom_id_assoc]

namespace IsImageBasis

variable {L : C ⥤ D} [L.Additive] {R : D ⥤ C} (adj : L ⊣ R) {N N' : D} {ξ : ∀ i, L.obj (M i) ⟶ N}
  (h : IsImageBasis L ξ) {ξ' : ∀ i, L.obj (M' i) ⟶ N'} {P : C ⥤ C} [P.Additive]

include adj h

/-- A basis stays a basis after a localisation. -/
theorem of_unit (η : 𝟭 C ⟶ P) {μ : ∀ i, M i ⟶ M' i} {ν : N ⟶ N'}
    (hξ : ∀ i, L.map (μ i) ≫ ξ' i = ξ i ≫ ν) (hμ : ∀ i, IsIso (P.map (μ i)))
    (hM : ∀ i, IsIso (η.app (M' i))) (hν : IsIso (P.map (R.map ν)))
    (hN : IsIso (η.app (R.obj N'))) : IsImageBasis L ξ' := by
  have h₁ : biproduct.map μ ≫ sumAdjunct adj ξ' = sumAdjunct adj ξ ≫ R.map ν :=
    biproduct.hom_ext' _ _ fun i ↦ by
      rw [sumAdjunct, sumAdjunct, biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc,
        ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, hξ]
  have := (isImageBasis_iff_isIso adj ξ).1 h
  have := isIso_map_biproduct_map hμ
  have := isIso_app_biproduct hM
  have h₂ : IsIso (P.map (biproduct.map μ) ≫ P.map (sumAdjunct adj ξ')) := by
    rw [← P.map_comp, h₁, P.map_comp]
    infer_instance
  have := IsIso.of_isIso_comp_left (P.map (biproduct.map μ)) (P.map (sumAdjunct adj ξ'))
  refine (isImageBasis_iff_isIso adj ξ').2 (@IsIso.of_isIso_comp_right _ _ _ _ _ _
    (η.app (R.obj N')) hN ?_)
  have h₃ : sumAdjunct adj ξ' ≫ η.app (R.obj N') = _ := η.naturality (sumAdjunct adj ξ')
  rw [h₃]
  infer_instance

/-- A basis stays a basis after a colocalisation. -/
theorem of_counit (τ : P ⟶ 𝟭 C) {μ : ∀ i, M' i ⟶ M i} {ν : N' ⟶ N}
    (hξ : ∀ i, ξ' i ≫ ν = L.map (μ i) ≫ ξ i) (hμ : ∀ i, IsIso (P.map (μ i)))
    (hM : ∀ i, IsIso (τ.app (M' i))) (hν : IsIso (P.map (R.map ν)))
    (hN : IsIso (τ.app (R.obj N'))) : IsImageBasis L ξ' := by
  have h₁ : sumAdjunct adj ξ' ≫ R.map ν = biproduct.map μ ≫ sumAdjunct adj ξ :=
    biproduct.hom_ext' _ _ fun i ↦ by
      rw [sumAdjunct, sumAdjunct, biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc,
        ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, hξ]
  have := (isImageBasis_iff_isIso adj ξ).1 h
  have := isIso_map_biproduct_map hμ
  have := isIso_app_biproduct hM
  have h₂ : IsIso (P.map (sumAdjunct adj ξ') ≫ P.map (R.map ν)) := by
    rw [← P.map_comp, h₁, P.map_comp]
    infer_instance
  have := IsIso.of_isIso_comp_right (P.map (sumAdjunct adj ξ')) (P.map (R.map ν))
  refine (isImageBasis_iff_isIso adj ξ').2 (@IsIso.of_isIso_comp_left _ _ _ _ _ (τ.app (⨁ M')) _
    ‹_› ?_)
  have h₃ : τ.app (⨁ M') ≫ sumAdjunct adj ξ' = _ := (τ.naturality (sumAdjunct adj ξ')).symm
  rw [h₃]
  infer_instance

end IsImageBasis

end FurtherNotions.WebsterWilliamson
