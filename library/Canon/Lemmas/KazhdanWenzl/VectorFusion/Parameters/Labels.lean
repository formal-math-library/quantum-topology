/-
The graph of the weights that label the simple objects of a category.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Graph
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Weights
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedPointed

/-!
# The graph of the weights

* `TubaWenzl.exists_retracts_of_finrank`: an object with simple summands of multiplicity one.
* `TubaWenzl.vectorNbr`: the weights one step away from a weight.
* `TubaWenzl.IsVectorLabelling.exists_retracts`: the product of a labelled object with the
  generator.
* `TubaWenzl.IsVectorLabelling.isGraphLabelling`: labels by weights, none of them linked to itself,
  are labels by the vertices of a graph.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl

section Retracts

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- An object whose simple summands are known and have multiplicity one is their direct sum. -/
theorem exists_retracts_of_finrank {Z : C} {J : Type*} [Fintype J] {S : J → C}
    (hS : ∀ j, Simple (S j)) (hne : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (h1 : ∀ j, Module.finrank k (S j ⟶ Z) = 1)
    (hcov : ∀ W : C, Simple W → (∃ f : W ⟶ Z, f ≠ 0) → ∃ j, Nonempty (W ≅ S j)) :
    ∃ s : ∀ j, Retract (S j) Z, ∑ j, (s j).r ≫ (s j).i = 𝟙 Z := by
  classical
  have hgen (j : J) : ∃ f : S j ⟶ Z, f ≠ 0 ∧ ∀ g, ∃ c : k, c • f = g := finrank_eq_one_iff'.1 (h1 j)
  choose i hi hspan using hgen
  choose r hr using fun j => GroupTheoretical.exists_retraction_of_ne_zero k (hi j)
  refine ⟨fun j => ⟨i j, r j, hr j⟩, ?_⟩
  have key (W : C) (hW : Simple W) (f : W ⟶ Z) : f ≫ ∑ j, r j ≫ i j = f := by
    by_cases hf : f = 0
    · rw [hf, zero_comp]
    obtain ⟨j, ⟨e⟩⟩ := hcov W hW ⟨f, hf⟩
    obtain ⟨c, hc⟩ := hspan j (e.inv ≫ f)
    have : i j ≫ ∑ l, r l ≫ i l = i j := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [← Category.assoc, hr, Category.id_comp]
      · exact fun l _ hl => by rw [← Category.assoc, hne j l hl.symm (i j ≫ r l), zero_comp]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [show f = e.hom ≫ (c • i j) by rw [hc, e.hom_inv_id_assoc], Category.assoc,
      Linear.smul_comp, this]
  obtain ⟨E⟩ := nonempty_decomposition_out k Z
  calc ∑ j, r j ≫ i j = (∑ l, E.π l ≫ E.ι l) ≫ ∑ j, r j ≫ i j := by rw [E.total, Category.id_comp]
    _ = 𝟙 Z := by
      rw [Preadditive.sum_comp, ← E.total]
      exact Finset.sum_congr rfl fun l _ => by rw [Category.assoc, key _ inferInstance]

end Retracts

section Graph

variable {n : ℕ} {S : Set (Fin n → ℤ)}

/-- The weights of `S` one step away from a weight. -/
noncomputable def vectorNbr (S : Set (Fin n → ℤ)) (x : S) : Finset S := by
  classical
  exact ((Finset.univ.image fun i => x.1 + Pi.single i 1) ∪
    Finset.univ.image fun i => x.1 - Pi.single i 1).subtype (· ∈ S)

/-- The neighbours of a weight are the weights one step away. -/
theorem mem_vectorNbr {x y : S} : y ∈ vectorNbr S x ↔ VectorStep x.1 y.1 := by
  classical
  simp only [vectorNbr, Finset.mem_subtype, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, VectorStep, exists_or, eq_comm]

/-- A step can be taken back. -/
theorem VectorStep.symm {x y : Fin n → ℤ} (h : VectorStep x y) : VectorStep y x := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨i, Or.inr (add_sub_cancel_right _ _).symm⟩
  · exact ⟨i, Or.inl (sub_add_cancel _ _).symm⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] {L : (Fin n → ℤ) → C} {X : C}

omit [IsSemisimple C] in
/-- There are no morphisms between the objects of different weights. -/
theorem IsVectorLabelling.hom_eq_zero {loop : Set (Fin n → ℤ)} (h : IsVectorLabelling S loop L X)
    {x y : Fin n → ℤ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (f : L x ⟶ L y) : f = 0 := by
  have := h.simple x hx
  have := h.simple y hy
  have := IsLocallyFinite.hasKernels ℂ C
  by_contra hf
  have := isIso_of_hom_simple hf
  exact hxy ((h.existsUnique (L x) (h.simple x hx)).unique ⟨hx, ⟨Iso.refl _⟩⟩ ⟨hy, ⟨asIso f⟩⟩)

open Classical in
omit [IsTensor ℂ C] [IsSemisimple C] in
/-- The multiplicities in the product with the generator, when no weight is linked to itself. -/
theorem IsVectorLabelling.finrank_hom_tensor (h : IsVectorLabelling S ∅ L X) {x y : Fin n → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) :
    Module.finrank ℂ (L y ⟶ L x ⊗ X) = if VectorStep x y then 1 else 0 := by
  rw [h.finrank_hom x hx y hy, if_neg (Set.notMem_empty x)]
  by_cases hxy : y = x
  · rw [if_pos hxy, if_neg]
    rintro ⟨i, hi | hi⟩
    · have := congrFun hi i
      simp [hxy] at this
    · have := congrFun hi i
      simp [hxy, eq_sub_iff_add_eq] at this
  · rw [if_neg hxy]
    exact if_congr Iff.rfl rfl rfl

/-- The product with the generator is the sum of the objects of the weights one step away, however
these are listed. -/
theorem IsVectorLabelling.exists_retracts (h : IsVectorLabelling S ∅ L X) {x : Fin n → ℤ}
    (hx : x ∈ S) {J : Type*} [Fintype J] {y : J → Fin n → ℤ} (hy : ∀ j, y j ∈ S)
    (hinj : Function.Injective y) (hstep : ∀ j, VectorStep x (y j))
    (hcov : ∀ z ∈ S, VectorStep x z → ∃ j, y j = z) :
    ∃ s : ∀ j, Retract (L (y j)) (L x ⊗ X), ∑ j, (s j).r ≫ (s j).i = 𝟙 (L x ⊗ X) := by
  refine exists_retracts_of_finrank ℂ (fun j => h.simple _ (hy j))
    (fun i j hij f => h.hom_eq_zero (hy i) (hy j) (fun e => hij (hinj e)) f) (fun j => ?_)
    fun W hW ⟨f, hf⟩ => ?_
  · rw [h.finrank_hom_tensor hx (hy j), if_pos (hstep j)]
  · obtain ⟨z, ⟨hz, ⟨e⟩⟩, -⟩ := h.existsUnique W hW
    have := IsLocallyFinite.finite_hom (k := ℂ) (L z) (L x ⊗ X)
    have h0 := h.finrank_hom_tensor hx hz
    have hf' : e.inv ≫ f ≠ 0 := fun h => hf (by rw [← e.hom_inv_id_assoc f, h, comp_zero])
    by_cases hs : VectorStep x z
    · obtain ⟨j, rfl⟩ := hcov z hz hs
      exact ⟨j, ⟨e⟩⟩
    · rw [if_neg hs] at h0
      exact absurd ((Module.finrank_zero_iff.1 h0).elim _ _) hf'

/-- **Labels by weights are labels by the vertices of a graph.** -/
theorem IsVectorLabelling.isGraphLabelling (h : IsVectorLabelling S ∅ L X) :
    IsGraphLabelling (vectorNbr S) (fun x => L x) X where
  simple x := h.simple x x.2
  hom_eq_zero hxy f := h.hom_eq_zero (Subtype.prop _) (Subtype.prop _)
    (fun e => hxy (Subtype.ext e)) f
  exists_retracts x := h.exists_retracts x.2 (y := fun y : vectorNbr S x => y.1.1) (fun y => y.1.2)
    (fun _ _ e => Subtype.ext (Subtype.ext e)) (fun y => mem_vectorNbr.1 y.2)
    fun z hz hs => ⟨⟨⟨z, hz⟩, mem_vectorNbr.2 hs⟩, rfl⟩

end Graph

end TubaWenzl
