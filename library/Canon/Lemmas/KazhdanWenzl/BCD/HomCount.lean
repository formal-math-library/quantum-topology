import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Counting morphisms in a semisimple multitensor category

Let `k` be algebraically closed and `C` a semisimple multitensor category over `k`.

* `TensorCat.finrank_hom_symm`: `dim (Y ⟶ Z) = dim (Z ⟶ Y)`.
* `TensorCat.finrank_hom_eq_of_mk_eq`: it depends only on the classes in the Grothendieck ring.
* `TensorCat.finrank_hom_tensor_right`: it moves a factor with an exact pairing to the other
  side.
* `TensorCat.sum_mul_le_finrank_hom`, `TensorCat.finrank_hom_eq_sum_mul`: a finite family of
  pairwise non-isomorphic simple objects bounds it below by the products of the multiplicities,
  with equality when no other simple object occurs in both.
* `TensorCat.nonempty_exactPairing_of_hom`: two simple objects with a non-zero morphism from
  the unit object to their product are dual to each other.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

/-- The dimensions of the morphism spaces in the two directions agree. -/
theorem finrank_hom_symm (Y Z : C) : finrank k (Y ⟶ Z) = finrank k (Z ⟶ Y) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨dY⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) (fun a : SimpleClass C => a.out)
    SimpleClass.exists_nonempty_iso_out Y
  obtain ⟨dZ⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) (fun a : SimpleClass C => a.out)
    SimpleClass.exists_nonempty_iso_out Z
  exact dY.finrank_hom_symm dZ SimpleClass.homOrthogonal_out
    (fun a f => FSymbol.exists_eq_smul_id_of_simple (k := k) a.out f) (fun a => id_nonzero a.out)

/-- The dimension of a space of morphisms depends only on the class of the target. -/
theorem finrank_hom_eq_of_mk_eq (Y : C) {Z Z' : C}
    (h : (GrothendieckRing.mk Z : GrothendieckRing C) = GrothendieckRing.mk Z') :
    finrank k (Y ⟶ Z) = finrank k (Y ⟶ Z') := by
  obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_mk_eq k h
  exact (Linear.homCongr k (Iso.refl Y) e).finrank_eq

omit [IsAlgClosed k] [IsSemisimple C] in
/-- An exact pairing moves a tensor factor from the source to the target. -/
theorem finrank_hom_tensor_right (Y A A' Z : C) [ExactPairing A A'] :
    finrank k (Y ⊗ A ⟶ Z) = finrank k (Y ⟶ Z ⊗ A') := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact (tensorRightHomLinearEquiv (k := k) Y A A' Z).finrank_eq

omit [IsSemisimple C] in
/-- The endomorphisms of a simple object have dimension `1`. -/
theorem finrank_end_simple (S : C) [Simple S] : finrank k (S ⟶ S) = 1 := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.finite_hom (k := k) S S
  exact finrank_endomorphism_simple_eq_one k S

omit [IsAlgClosed k] [IsSemisimple C] in
/-- Non-isomorphic simple objects have no morphisms between them. -/
theorem finrank_hom_simple_eq_zero {S T : C} [Simple S] [Simple T] (h : IsEmpty (S ≅ T)) :
    finrank k (S ⟶ T) = 0 := by
  have := IsLocallyFinite.hasKernels k C
  exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h.false e

variable {ι : Type*} [Fintype ι] {S : ι → C} [∀ i, Simple (S i)]

/-- The multiplicities of a family of pairwise non-isomorphic simple objects bound the
dimension of a space of morphisms from below; they give it when no other simple object occurs
in both objects. -/
theorem sum_mul_le_and_eq (hS : ∀ i j, Nonempty (S i ≅ S j) → i = j) (Y Z : C) :
    ∑ i, finrank k (S i ⟶ Y) * finrank k (S i ⟶ Z) ≤ finrank k (Y ⟶ Z) ∧
      ((∀ (T : C) [Simple T], (∀ i, IsEmpty (T ≅ S i)) →
          finrank k (T ⟶ Y) = 0 ∨ finrank k (T ⟶ Z) = 0) →
        finrank k (Y ⟶ Z) = ∑ i, finrank k (S i ⟶ Y) * finrank k (S i ⟶ Z)) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  let X : SimpleClass C → C := fun a => a.out
  have o : HomOrthogonal X := SimpleClass.homOrthogonal_out
  have hs : ∀ a (f : X a ⟶ X a), ∃ c : k, f = c • 𝟙 (X a) := fun a f =>
    FSymbol.exists_eq_smul_id_of_simple (k := k) (X a) f
  have h0 : ∀ a, 𝟙 (X a) ≠ 0 := fun a => id_nonzero a.out
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) X
    SimpleClass.exists_nonempty_iso_out Z
  have hfin : ∀ a, Module.Finite k (X a ⟶ Y) := fun a => IsLocallyFinite.finite_hom _ _
  choose σ hσ using fun i => SimpleClass.exists_nonempty_iso_out (S i) inferInstance
  have hinj : Function.Injective σ := fun i j hij => hS i j <| by
    obtain ⟨e⟩ := hσ i
    obtain ⟨e'⟩ := hσ j
    exact ⟨e ≪≫ eqToIso (congrArg (fun a : SimpleClass C => a.out) hij) ≪≫ e'.symm⟩
  have hiso : ∀ i (W : C), finrank k (S i ⟶ W) = finrank k (X (σ i) ⟶ W) := fun i W => by
    obtain ⟨e⟩ := hσ i
    exact (Linear.homCongr k e (Iso.refl W)).finrank_eq
  have htot : finrank k (Y ⟶ Z) = ∑ j, finrank k (X (D.idx j) ⟶ Y) := by
    rw [finrank_hom_symm, D.finrank_hom_eq_sum]
  have hpart : ∑ i, finrank k (S i ⟶ Y) * finrank k (S i ⟶ Z) =
      ∑ j ∈ Finset.univ.filter fun j => D.idx j ∈ Finset.univ.map ⟨σ, hinj⟩,
        finrank k (X (D.idx j) ⟶ Y) := by
    have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin D.n)).filter
        (fun j => D.idx j ∈ Finset.univ.map ⟨σ, hinj⟩),
        D.idx j ∈ Finset.univ.map ⟨σ, hinj⟩ := fun j hj => (Finset.mem_filter.1 hj).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : ((Finset.univ : Finset (Fin D.n)).filter
        (fun j => D.idx j ∈ Finset.univ.map ⟨σ, hinj⟩)).filter (fun j => D.idx j = σ i) =
        Finset.univ.filter fun j => D.idx j = σ i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [Function.Embedding.coeFn_mk, hset,
      Finset.sum_eq_card_nsmul (b := finrank k (X (σ i) ⟶ Y))
        (fun j hj => by rw [(Finset.mem_filter.1 hj).2]),
      hiso, hiso i Z, D.finrank_hom o hs h0 (σ i), Fintype.card_subtype, smul_eq_mul, mul_comm]
  refine ⟨?_, fun hsupp => ?_⟩
  · rw [hpart, htot]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · rw [hpart, htot]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
    have hne : ∀ i, IsEmpty (X (D.idx j) ≅ S i) := fun i => ⟨fun e => hj <| by
      obtain ⟨e'⟩ := hσ i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨i, (SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e'⟩).symm⟩⟩
    refine (hsupp (X (D.idx j)) hne).resolve_right fun h => ?_
    rw [D.finrank_hom o hs h0] at h
    exact (Fintype.card_eq_zero_iff.1 h).false ⟨j, rfl⟩

/-- The multiplicities of a family of pairwise non-isomorphic simple objects bound the
dimension of a space of morphisms from below. -/
theorem sum_mul_le_finrank_hom (hS : ∀ i j, Nonempty (S i ≅ S j) → i = j) (Y Z : C) :
    ∑ i, finrank k (S i ⟶ Y) * finrank k (S i ⟶ Z) ≤ finrank k (Y ⟶ Z) :=
  (sum_mul_le_and_eq k hS Y Z).1

/-- The dimension of a space of morphisms is the sum of the products of the multiplicities
over a family of pairwise non-isomorphic simple objects outside of which no simple object
occurs in both objects. -/
theorem finrank_hom_eq_sum_mul (hS : ∀ i j, Nonempty (S i ≅ S j) → i = j) {Y Z : C}
    (h : ∀ (T : C) [Simple T], (∀ i, IsEmpty (T ≅ S i)) →
      finrank k (T ⟶ Y) = 0 ∨ finrank k (T ⟶ Z) = 0) :
    finrank k (Y ⟶ Z) = ∑ i, finrank k (S i ⟶ Y) * finrank k (S i ⟶ Z) :=
  (sum_mul_le_and_eq k hS Y Z).2 h

omit [Fintype ι] in
include k in
/-- Simple objects `A`, `B` with a non-zero morphism `𝟙 ⟶ A ⊗ B` form an exact pairing. -/
theorem nonempty_exactPairing_of_hom {A B : C} [Simple A] [Simple B]
    (h : ∃ f : 𝟙_ C ⟶ A ⊗ B, f ≠ 0) : Nonempty (ExactPairing A B) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨f, hf⟩ := h
  obtain ⟨A', ⟨p⟩⟩ := IsMultitensor.exists_rightDual k A
  have : Simple A' := simple_of_exactPairing_left k A A'
  let g : A' ⟶ B := (ρ_ A').inv ≫ (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) A A' B).symm f
  have hg : g ≠ 0 := fun h0 => hf <| by
    have h1 : (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) A A' B).symm f = 0 := by
      rw [← cancel_epi (ρ_ A').inv]
      simpa [g] using h0
    rw [← LinearEquiv.map_eq_zero_iff (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) A A' B).symm]
    exact h1
  have := isIso_of_hom_simple hg
  exact ⟨exactPairingCongrRight (asIso g).symm⟩

end TensorCat
