/-
A rational symmetric form with two large isotropic subspaces has signature zero.
-/
import Canon.Lemmas.Inertia.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Signature zero from two isotropic subspaces

Let `B` be a symmetric rational matrix, possibly singular, with isotropic subspaces `R`, `R'`
that contain a subspace `N` and whose sum contains the orthogonal complement of `N`.  Then the
signature of `B` as a real matrix is `0`.

## Main results

* `Matrix.signature_map_ratCast_eq_zero_of_isotropic_sup`.
-/

namespace Matrix

open Module

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An isotropic subspace has at most the dimension of the negative inertia plus the nullity,
and likewise for the positive inertia. -/
theorem IsHermitian.finrank_add_posInertia_le_of_isotropic' {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (L : Submodule ℝ (n → ℝ)) (hL : ∀ v ∈ L, v ⬝ᵥ B *ᵥ v = 0) :
    finrank ℝ L + B.posInertia ≤ Fintype.card n := by
  obtain ⟨W, hWd, hW⟩ := hB.exists_finrank_eq_posInertia
  have hd : Disjoint L W := Submodule.disjoint_def.2 fun v hv hv' => by
    by_contra hne
    exact (hW v hv' hne).ne' (hL v hv)
  have h := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [finrank_fintype_fun_eq_card] at h
  omega

/-- The positive and the negative inertia of a symmetric matrix add up to its rank. -/
theorem IsHermitian.posInertia_add_negInertia_eq_rank {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.posInertia + B.negInertia = B.rank := by
  rw [posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB,
    hB.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Fintype.card_subtype,
    Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp [lt_or_lt_iff_ne, eq_comm]
  · exact Finset.disjoint_left.2 fun i hi hi' => by
      simp only [Finset.mem_filter] at hi hi'
      exact lt_asymm hi.2 hi'.2

omit [DecidableEq n] in
/-- A rational isotropic subspace gives a real isotropic subspace of the same dimension. -/
theorem exists_real_submodule_of_rat (B : Matrix n n ℚ) (L : Submodule ℚ (n → ℚ))
    (hL : ∀ u ∈ L, ∀ v ∈ L, u ⬝ᵥ B *ᵥ v = 0) :
    ∃ M : Submodule ℝ (n → ℝ), finrank ℝ M = finrank ℚ L ∧
      ∀ v ∈ M, v ⬝ᵥ (B.map (algebraMap ℚ ℝ)) *ᵥ v = 0 := by
  let b := Module.finBasis ℚ L
  let v : Fin (finrank ℚ L) → n → ℝ := fun i => algebraMap ℚ ℝ ∘ (b i : n → ℚ)
  have hind : LinearIndependent ℝ v := by
    have h : LinearIndependent ℚ fun i => (b i : n → ℚ) :=
      b.linearIndependent.map' L.subtype L.ker_subtype
    exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).2 h
  refine ⟨Submodule.span ℝ (Set.range v), by
    rw [finrank_span_eq_card hind, Fintype.card_fin], fun x hx => ?_⟩
  have key : ∀ i j, v i ⬝ᵥ (B.map (algebraMap ℚ ℝ)) *ᵥ v j = 0 := by
    intro i j
    have h := congrArg (algebraMap ℚ ℝ) (hL _ (b i).2 _ (b j).2)
    rw [RingHom.map_dotProduct, map_zero] at h
    rw [← h]
    congr 1
    ext k
    exact (RingHom.map_mulVec (algebraMap ℚ ℝ) B _ k).symm
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  simp [mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, key]

omit [DecidableEq n] in
/-- The rank of a rational matrix is at most its rank as a real matrix. -/
theorem rank_le_rank_map_ratCast (B : Matrix n n ℚ) :
    B.rank ≤ (B.map (algebraMap ℚ ℝ)).rank := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  obtain ⟨κ, a, -, hspan, hind⟩ := exists_linearIndependent' ℚ B.col
  have := Fintype.ofFinite (Set.range B.col)
  have hfin : Finite κ := hind.finite
  have := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hind]
  have h : LinearIndependent ℝ ((B.map (algebraMap ℚ ℝ)).col ∘ a) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).2 hind
  rw [← finrank_span_eq_card h]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- **Signature zero from two isotropic subspaces.**  If a symmetric rational matrix has
isotropic subspaces `R`, `R'` containing `N` whose sum contains every vector orthogonal to `N`,
then its signature as a real matrix is `0`. -/
theorem signature_map_ratCast_eq_zero_of_isotropic_sup {B : Matrix n n ℚ} (hB : B.IsSymm)
    (N R R' : Submodule ℚ (n → ℚ)) (hNR : N ≤ R) (hNR' : N ≤ R')
    (hR : ∀ u ∈ R, ∀ v ∈ R, u ⬝ᵥ B *ᵥ v = 0) (hR' : ∀ u ∈ R', ∀ v ∈ R', u ⬝ᵥ B *ᵥ v = 0)
    (hN : ∀ u, (∀ v ∈ N, v ⬝ᵥ B *ᵥ u = 0) → u ∈ R ⊔ R') :
    (B.map (algebraMap ℚ ℝ)).signature = 0 := by
  set φ : LinearMap.BilinForm ℚ (n → ℚ) := Matrix.toBilin' B with hφ
  have hval : ∀ u v, φ u v = u ⬝ᵥ B *ᵥ v := fun u v => Matrix.toBilin'_apply' B u v
  have hrefl : φ.IsRefl := by
    intro u v h
    rw [hval] at h ⊢
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
    exact h
  set Z : Submodule ℚ (n → ℚ) := LinearMap.ker B.mulVecLin with hZ
  have hZmem : ∀ z, z ∈ Z ↔ B *ᵥ z = 0 := fun z => by rw [hZ, LinearMap.mem_ker, mulVecLin_apply]
  have hZ' : ∀ z ∈ Z, ∀ u, z ⬝ᵥ B *ᵥ u = 0 ∧ u ⬝ᵥ B *ᵥ z = 0 := by
    intro z hz u
    have h : u ⬝ᵥ B *ᵥ z = 0 := by rw [(hZmem z).1 hz, dotProduct_zero]
    exact ⟨by rw [← hval]; exact hrefl _ _ ((hval _ _).trans h), h⟩
  have hiso : ∀ S : Submodule ℚ (n → ℚ), (∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ B *ᵥ v = 0) →
      ∀ u ∈ S ⊔ Z, ∀ v ∈ S ⊔ Z, u ⬝ᵥ B *ᵥ v = 0 := by
    intro S hS u hu v hv
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨t, ht, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    simp [add_dotProduct, mulVec_add, hS s hs t ht, (hZmem w).1 hw, (hZ' z hz t).1]
  have hsub : φ.orthogonal (N ⊔ Z) ≤ (R ⊔ Z) ⊔ (R' ⊔ Z) := by
    intro u hu
    have h := hN u fun v hv => by
      rw [← hval]
      exact hu v (le_sup_left (b := Z) hv)
    exact (sup_le_sup le_sup_left le_sup_left : R ⊔ R' ≤ (R ⊔ Z) ⊔ (R' ⊔ Z)) h
  have htop : φ.orthogonal (⊤ : Submodule ℚ (n → ℚ)) = Z := by
    ext z
    refine ⟨fun h => (hZmem z).2 (funext fun i => ?_), fun h u _ => ?_⟩
    · have := h (Pi.single i 1) Submodule.mem_top
      rw [hval, single_one_dotProduct] at this
      exact this
    · rw [hval]
      exact (hZ' z h u).2
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl (N ⊔ Z)
  rw [finrank_fintype_fun_eq_card, htop, inf_eq_right.2 (le_sup_right : Z ≤ N ⊔ Z)] at hdim
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (R ⊔ Z) (R' ⊔ Z)
  have h2 := Submodule.finrank_mono hsub
  have h3 : finrank ℚ (N ⊔ Z : Submodule ℚ (n → ℚ)) ≤
      finrank ℚ ((R ⊔ Z) ⊓ (R' ⊔ Z) : Submodule ℚ (n → ℚ)) :=
    Submodule.finrank_mono (le_inf (sup_le_sup_right hNR Z) (sup_le_sup_right hNR' Z))
  set A := B.map (algebraMap ℚ ℝ) with hA
  have hAh : A.IsHermitian := by
    ext i j
    simp [hA, hB.apply i j]
  have hAn : (-A).IsHermitian := hAh.neg
  have hrank := hAh.posInertia_add_negInertia_eq_rank
  have hle : B.rank ≤ A.rank := rank_le_rank_map_ratCast B
  have hker : finrank ℚ Z + B.rank = Fintype.card n := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [finrank_fintype_fun_eq_card] at h
    rw [hZ, Matrix.rank]
    omega
  have bound : ∀ S : Submodule ℚ (n → ℚ), (∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ B *ᵥ v = 0) →
      finrank ℚ S + A.posInertia ≤ Fintype.card n ∧
        finrank ℚ S + A.negInertia ≤ Fintype.card n := by
    intro S hS
    obtain ⟨M, hMd, hM⟩ := exists_real_submodule_of_rat B S hS
    refine ⟨hMd ▸ hAh.finrank_add_posInertia_le_of_isotropic' M hM, ?_⟩
    rw [negInertia_eq_posInertia_neg, ← hMd]
    exact hAn.finrank_add_posInertia_le_of_isotropic' M fun v hv => by
      rw [neg_mulVec, dotProduct_neg, hM v hv, neg_zero]
  obtain ⟨ha, hb⟩ := bound _ (hiso R hR)
  obtain ⟨ha', hb'⟩ := bound _ (hiso R' hR')
  rw [signature]
  omega

end Matrix
