/-
Morphisms to the unit from values of braided functors on super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction

/-!
# Morphisms to the unit on the even part

Let `K` be a braided functor from super vector spaces to a semisimple braided category.  There are no
morphisms to the unit from the values of `K` at odd vector spaces.  So a morphism to the unit from a
value of `K` is determined by the even part.

* `FurtherProofs.MultifusionClassification.eq_of_even`: morphisms that agree on the even part are
  equal.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [IsLocallyFinite k D] [IsSemisimple D]

include k in
/-- There are no morphisms to the unit from an object with self-braiding `-1`. -/
theorem eq_zero_of_braiding (h2 : (2 : k) ≠ 0) {S : D} (hS : (β_ S S).hom = -𝟙 (S ⊗ S))
    (y : S ⟶ 𝟙_ D) : y = 0 := by
  obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k y
  have h1 : y ⊗ₘ y = 0 := by
    have h3 := BraidedCategory.braiding_naturality y y
    rw [hS, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id,
      Preadditive.neg_comp, Category.id_comp, eq_neg_iff_add_eq_zero, ← two_smul k] at h3
    exact (smul_eq_zero.1 h3).resolve_left h2
  have h3 : (s ≫ y) ≫ s ≫ y = 0 := by
    have h4 : (s ≫ y) ≫ s ≫ y = (λ_ (𝟙_ D)).inv ≫ (s ⊗ₘ s) ≫ (y ⊗ₘ y) ≫ (λ_ (𝟙_ D)).hom := by
      rw [tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc,
        leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc, unitors_inv_equal,
        Iso.inv_hom_id_assoc]
    rw [h4, h1, zero_comp, comp_zero, comp_zero]
  have h4 : y ≫ (s ≫ y) ≫ s ≫ y = y := by
    rw [Category.assoc, reassoc_of% hs, hs]
  rw [← h4, h3, comp_zero]

/-- **A morphism to the unit is determined by the even part**, from a value of a braided functor on
super vector spaces. -/
theorem eq_of_even [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (K : (SuperVec k).1 ⥤ D) [K.Braided]
    [K.Additive] {v : (SuperVec k).1} {g g' : K.obj v ⟶ 𝟙_ D}
    (h : ∀ a : 𝟙_ (SuperVec k).1 ⟶ v, K.map a ≫ g = K.map a ≫ g') : g = g' := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : HasKernels (SuperVec k).1 := IsLocallyFinite.hasKernels k _
  obtain ⟨m, s, i, p, hsum⟩ := exists_simpleClass_decomposition k v
  have h1 (j : Fin m) : K.map (i j) ≫ g = K.map (i j) ≫ g' := by
    have : Simple (s j).out := inferInstance
    obtain ⟨⟨φ⟩⟩ | hβ := braiding_of_simple k (s j).out
    · rw [← cancel_epi (K.map φ.inv), ← K.map_comp_assoc, ← K.map_comp_assoc, h]
    · have h3 : (β_ (K.obj (s j).out) (K.obj (s j).out)).hom = -𝟙 _ := by
        rw [← cancel_mono (Functor.LaxMonoidal.μ K _ _), ← Functor.LaxBraided.braided, hβ,
          K.map_neg, K.map_id]
        simp
      rw [eq_zero_of_braiding k h2 h3 (_ ≫ g), eq_zero_of_braiding k h2 h3 (_ ≫ g')]
  rw [← Category.id_comp g, ← Category.id_comp g', ← K.map_id, ← hsum, K.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [K.map_comp, Category.assoc, Category.assoc, h1]

end FurtherProofs.MultifusionClassification
