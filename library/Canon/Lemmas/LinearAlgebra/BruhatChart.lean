/-
Bruhat cells of invertible matrices and the chart of the big cell.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Fin.Basic

/-!
# Bruhat cells

An invertible matrix over a field is a permutation matrix times a lower unitriangular matrix
supported on the inversions of the permutation times an upper triangular matrix.  The largest cell
is that of the reversal; on the matrices with non-zero leading minors the lower unitriangular
factor is given by quotients of minors.

## Main definitions and statements

* `Matrix.inversionSet`, `Matrix.card_inversionSet_le`, `Matrix.card_inversionSet_eq_iff`.
* `Matrix.cellMatrix`, `Matrix.exists_bruhat`: the decomposition.
* `Matrix.lowerFactor`, `Matrix.lowerFactor_mul_upper`: the chart.
* `Matrix.stabilizerSet`, `Matrix.apply_eq_zero_of_isUpperTriangular_conj`,
  `Matrix.card_stabilizerSet_add`: the upper triangular matrices that stay upper triangular after
  conjugation by a permutation.
-/

open Finset

namespace Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The pairs `(i, j)` with `j < i` whose order a permutation `s` reverses. -/
def inversionSet (s : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.2 < p.1 ∧ s p.1 < s p.2

theorem mem_inversionSet {s : Equiv.Perm (Fin m)} {p : Fin m × Fin m} :
    p ∈ inversionSet s ↔ p.2 < p.1 ∧ s p.1 < s p.2 := by
  simp [inversionSet]

/-- The number of places below the diagonal. -/
theorem card_filter_snd_lt_fst (m : ℕ) :
    #(univ.filter fun p : Fin m × Fin m => p.2 < p.1) = m * (m - 1) / 2 := by
  rw [card_filter, Fintype.sum_prod_type, ← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i)]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  exact (congrArg card (Finset.ext fun j => by simp)).trans (Fin.card_Iio i)

theorem card_inversionSet_le (s : Equiv.Perm (Fin m)) :
    #(inversionSet s) ≤ m * (m - 1) / 2 := by
  rw [← card_filter_snd_lt_fst m]
  exact card_le_card fun p hp => by simp [(mem_inversionSet.1 hp).1]

/-- Only the reversal inverts every pair. -/
theorem card_inversionSet_eq_iff (s : Equiv.Perm (Fin m)) :
    #(inversionSet s) = m * (m - 1) / 2 ↔ s = Fin.revPerm := by
  rw [← card_filter_snd_lt_fst m]
  constructor
  · intro h
    have hs : inversionSet s = univ.filter fun p : Fin m × Fin m => p.2 < p.1 :=
      eq_of_subset_of_card_le (fun p hp => by simp [(mem_inversionSet.1 hp).1]) h.ge
    have hmono : StrictMono fun i : Fin m => s i.rev := fun i j hij => by
      have hmem : (i.rev, j.rev) ∈ inversionSet s := by simp [hs, hij]
      exact (mem_inversionSet.1 hmem).2
    let e := hmono.orderIsoOfSurjective _ (s.surjective.comp Fin.rev_surjective)
    refine Equiv.ext fun i => Fin.ext ?_
    have := Fin.coe_orderIso_apply e i.rev
    simpa [e] using this
  · rintro rfl
    refine congrArg card (Finset.ext fun p => ?_)
    simp [mem_inversionSet]

/-- Inversion of a permutation does not change the number of inversions. -/
theorem card_inversionSet_symm (s : Equiv.Perm (Fin m)) :
    #(inversionSet s.symm) = #(inversionSet s) := by
  refine (card_bij' (fun p _ => (s p.2, s p.1)) (fun p _ => (s.symm p.2, s.symm p.1))
    (fun p hp => ?_) (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_)).symm
  all_goals simp_all [mem_inversionSet]

/-- The lower unitriangular matrix with given entries at the inversions of `s` and zero at the
other places off the diagonal. -/
def cellMatrix (s : Equiv.Perm (Fin m)) (x : inversionSet s → K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => if h : (i, j) ∈ inversionSet s then x ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem cellMatrix_apply (s : Equiv.Perm (Fin m)) (x : inversionSet s → K) (i j : Fin m) :
    cellMatrix s x i j =
      if h : (i, j) ∈ inversionSet s then x ⟨(i, j), h⟩ else if i = j then 1 else 0 := rfl

theorem cellMatrix_self (s : Equiv.Perm (Fin m)) (x : inversionSet s → K) (i : Fin m) :
    cellMatrix s x i i = 1 := by
  simp [cellMatrix_apply, mem_inversionSet]

theorem cellMatrix_of_lt (s : Equiv.Perm (Fin m)) (x : inversionSet s → K) {i j : Fin m}
    (h : i < j) : cellMatrix s x i j = 0 := by
  simp [cellMatrix_apply, mem_inversionSet, h.not_gt, h.ne]

theorem symm_permMatrix_mul_apply (s : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) K)
    (i j : Fin m) : (Equiv.Perm.permMatrix K s.symm * A) i j = A (s.symm i) j := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id]

/-- The first `n` columns of `h`, reduced by upper triangular column operations to have a one in
the row `s j`, zeros below it and zeros in the rows of the earlier pivots. -/
theorem exists_reducedColumns {h : Matrix (Fin m) (Fin m) K} (hh : h.det ≠ 0) {n : ℕ}
    (hn : n ≤ m) :
    ∃ (s : Fin m → Fin m) (R : Matrix (Fin m) (Fin m) K), ∀ j : Fin m, (j : ℕ) < n →
      R j j ≠ 0 ∧ (∀ i, j < i → R i j = 0) ∧ (h * R) (s j) j = 1 ∧
        (∀ i, s j < i → (h * R) i j = 0) ∧ ∀ i, i < j → (h * R) (s i) j = 0 := by
  induction n with
  | zero => exact ⟨id, 1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨s, R, hsR⟩ := ih (by omega)
    have hnm : n < m := hn
    let c : Fin m := ⟨n, hnm⟩
    have hclear : ∀ k ≤ n, ∃ r : Fin m → K, r c = 1 ∧ (∀ i, c < i → r i = 0) ∧
        ∀ i : Fin m, (i : ℕ) < k → (h *ᵥ r) (s i) = 0 := by
      intro k hk
      induction k with
      | zero => exact ⟨Pi.single c 1, by simp, fun i hi => by simp [hi.ne'], by simp⟩
      | succ k ih' =>
        obtain ⟨r, hrc, hr, hrz⟩ := ih' (by omega)
        let q : Fin m := ⟨k, by omega⟩
        have hq : q < c := Fin.lt_def.2 (by simp only [q, c]; omega)
        obtain ⟨-, hRlow, hone, -, hRz⟩ := hsR q (Fin.lt_def.1 hq)
        refine ⟨r - (h *ᵥ r) (s q) • fun i => R i q, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · simp [hrc, hRlow c hq]
        · simp [hr i hi, hRlow i (hq.trans hi)]
        · have hcol : (h *ᵥ fun i => R i q) (s i) = (h * R) (s i) q := rfl
          rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol]
          rcases (show (i : ℕ) ≤ k by omega).lt_or_eq with hlt | heq
          · rw [hrz i hlt, hRz i (Fin.lt_def.2 hlt), mul_zero, sub_zero]
          · obtain rfl : i = q := Fin.ext heq
            rw [hone, mul_one, sub_self]
    obtain ⟨r, hrc, hr, hrz⟩ := hclear n le_rfl
    have hne : h *ᵥ r ≠ 0 := fun h0 => by
      simpa [hrc] using congr_fun (eq_zero_of_mulVec_eq_zero hh h0) c
    classical
    have hsupp : (univ.filter fun i => (h *ᵥ r) i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact ⟨i, by simpa using hi⟩
    let p := (univ.filter fun i => (h *ᵥ r) i ≠ 0).max' hsupp
    have hp : (h *ᵥ r) p ≠ 0 :=
      (mem_filter.1 (max'_mem _ hsupp)).2
    have hbelow : ∀ i, p < i → (h *ᵥ r) i = 0 := fun i hi => by
      by_contra hne'
      exact hi.not_ge (le_max' _ i (by simpa using hne'))
    refine ⟨Function.update s c p, R.updateCol c (((h *ᵥ r) p)⁻¹ • r), fun j hj => ?_⟩
    have hsame : ∀ i, (h * R.updateCol c (((h *ᵥ r) p)⁻¹ • r)) i c =
        ((h *ᵥ r) p)⁻¹ * (h *ᵥ r) i := fun i => by
      simp [mul_apply, updateCol_self, mulVec, dotProduct, mul_sum, mul_left_comm]
    rcases eq_or_ne j c with rfl | hjc
    · refine ⟨by simp [updateCol_self, hrc, hp], fun i hi => by simp [updateCol_self, hr i hi],
        ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [Function.update_self, hsame, inv_mul_cancel₀ hp]
      · rw [Function.update_self] at hi
        rw [hsame, hbelow i hi, mul_zero]
      · rw [Function.update_of_ne hi.ne, hsame, hrz i (Fin.lt_def.1 hi), mul_zero]
    · have hjn : (j : ℕ) < n := by
        have : (j : ℕ) ≠ n := fun e => hjc (Fin.ext e)
        omega
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hsR j hjn
      have hcol : ∀ i, (h * R.updateCol c (((h *ᵥ r) p)⁻¹ • r)) i j = (h * R) i j := fun i => by
        simp [mul_apply, updateCol_ne hjc]
      refine ⟨by rwa [updateCol_ne hjc], fun i hi => by rw [updateCol_ne hjc]; exact h₂ i hi,
        by rw [Function.update_of_ne hjc, hcol]; exact h₃, fun i hi => ?_, fun i hi => ?_⟩
      · rw [Function.update_of_ne hjc] at hi
        rw [hcol]
        exact h₄ i hi
      · rw [Function.update_of_ne (hi.trans (Fin.lt_def.2 hjn : j < c)).ne, hcol]
        exact h₅ i hi

/-- **The Bruhat decomposition.**  An invertible matrix is a permutation matrix, which has a one
at each place `(s j, j)`, times a point of the cell of `s` times an upper triangular matrix. -/
theorem exists_bruhat {h : Matrix (Fin m) (Fin m) K} (hh : h.det ≠ 0) :
    ∃ (s : Equiv.Perm (Fin m)) (x : inversionSet s → K) (U : Matrix (Fin m) (Fin m) K),
      U.IsUpperTriangular ∧ U.det ≠ 0 ∧
        h = Equiv.Perm.permMatrix K s.symm * cellMatrix s x * U := by
  obtain ⟨s, R, hsR⟩ := exists_reducedColumns hh le_rfl
  have hsR' : ∀ j : Fin m, _ := fun j => hsR j j.isLt
  have hinj : Function.Injective s := by
    refine fun i j hij => (lt_trichotomy i j).elim (fun h' => ?_) fun h' => h'.elim id fun h' => ?_
    · have := (hsR' j).2.2.2.2 i h'
      rw [hij, (hsR' j).2.2.1] at this
      exact absurd this one_ne_zero
    · have := (hsR' i).2.2.2.2 j h'
      rw [← hij, (hsR' i).2.2.1] at this
      exact absurd this one_ne_zero
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective s hinj.bijective_of_finite
  have hσ : ∀ i, σ i = s i := fun _ => rfl
  have hR : R.IsUpperTriangular := fun i j hij => (hsR' j).2.1 i hij
  have hRdet : R.det ≠ 0 := by
    rw [det_of_isUpperTriangular hR]
    exact prod_ne_zero_iff.2 fun i _ => (hsR' i).1
  let := invertibleOfIsUnitDet R (isUnit_iff_ne_zero.2 hRdet)
  refine ⟨σ, fun p => (h * R) (σ p.1.1) p.1.2, R⁻¹, blockTriangular_inv_of_blockTriangular hR, ?_,
    ?_⟩
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hRdet
  · have hV : h * R = Equiv.Perm.permMatrix K σ.symm *
        cellMatrix σ fun p => (h * R) (σ p.1.1) p.1.2 := by
      ext i j
      obtain ⟨k, rfl⟩ := σ.surjective i
      rw [symm_permMatrix_mul_apply, Equiv.symm_apply_apply, cellMatrix_apply]
      split_ifs with hmem hkj
      · rfl
      · subst hkj
        exact (hsR' k).2.2.1
      · rw [mem_inversionSet, not_and, not_lt] at hmem
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · exact (hsR' j).2.2.2.2 k hlt
        · exact (hsR' j).2.2.2.1 _
            (lt_of_le_of_ne (hmem hgt) fun e => hkj (σ.injective e.symm))
    rw [← hV, Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]

/-- The leading minor of size `n`. -/
def leadingMinor (Q : Matrix (Fin m) (Fin m) K) (n : ℕ) (hn : n ≤ m) : K :=
  (Q.submatrix (Fin.castLE hn) (Fin.castLE hn)).det

/-- The minor of the rows before `j` and the row `i` in the columns up to `j`, over the leading
minor at `j`: the coordinates of the big cell. -/
def lowerFactor (Q : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => (Q.submatrix (Fin.snoc (fun k : Fin (j : ℕ) => Fin.castLE j.isLt.le k) i)
    (Fin.castLE j.isLt)).det / leadingMinor Q (j + 1) j.isLt

theorem lowerFactor_apply (Q : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    lowerFactor Q i j = (Q.submatrix (Fin.snoc (fun k : Fin (j : ℕ) => Fin.castLE j.isLt.le k) i)
      (Fin.castLE j.isLt)).det / leadingMinor Q (j + 1) j.isLt := rfl

/-- A minor in the leading columns of a product with an upper triangular matrix. -/
theorem submatrix_castLE_mul_upper (L : Matrix (Fin m) (Fin m) K)
    {U : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular) {n : ℕ} (hn : n ≤ m)
    (f : Fin n → Fin m) :
    (L * U).submatrix f (Fin.castLE hn) =
      L.submatrix f (Fin.castLE hn) * U.submatrix (Fin.castLE hn) (Fin.castLE hn) := by
  ext a b
  simp only [submatrix_apply, mul_apply]
  rw [← sum_image (f := fun k => L (f a) k * U k (Fin.castLE hn b))
    fun _ _ _ _ e => Fin.castLE_injective hn e]
  refine (sum_subset (subset_univ _) fun k _ hk => ?_).symm
  have hk' : n ≤ k := by
    by_contra hlt
    exact hk (mem_image.2 ⟨⟨k, Nat.lt_of_not_le hlt⟩, mem_univ _, Fin.ext rfl⟩)
  have hz : U k (Fin.castLE hn b) = 0 :=
    hU (show Fin.castLE hn b < k from b.isLt.trans_le hk')
  rw [hz, mul_zero]

/-- The leading minors of a product of a lower unitriangular and an upper triangular matrix. -/
theorem leadingMinor_mul_upper {L U : Matrix (Fin m) (Fin m) K} (hL : L.IsLowerTriangular)
    (hL₁ : ∀ i, L i i = 1) (hU : U.IsUpperTriangular) {n : ℕ} (hn : n ≤ m) :
    leadingMinor (L * U) n hn = ∏ k : Fin n, U (Fin.castLE hn k) (Fin.castLE hn k) := by
  have hU' : (U.submatrix (Fin.castLE hn) (Fin.castLE hn)).IsUpperTriangular :=
    fun a b hab => hU hab
  have hL' : (L.submatrix (Fin.castLE hn) (Fin.castLE hn)).IsLowerTriangular :=
    fun a b hab => hL hab
  rw [leadingMinor, submatrix_castLE_mul_upper L hU, det_mul,
    det_of_isLowerTriangular _ hL', det_of_isUpperTriangular hU']
  simp [hL₁]

theorem leadingMinor_mul_upper_ne_zero {L U : Matrix (Fin m) (Fin m) K}
    (hL : L.IsLowerTriangular) (hL₁ : ∀ i, L i i = 1) (hU : U.IsUpperTriangular)
    (hU₀ : U.det ≠ 0) {n : ℕ} (hn : n ≤ m) : leadingMinor (L * U) n hn ≠ 0 := by
  rw [det_of_isUpperTriangular hU, prod_ne_zero_iff] at hU₀
  rw [leadingMinor_mul_upper hL hL₁ hU]
  exact prod_ne_zero_iff.2 fun k _ => hU₀ _ (mem_univ _)

/-- The chart gives the lower unitriangular factor back. -/
theorem lowerFactor_mul_upper {L U : Matrix (Fin m) (Fin m) K} (hL : L.IsLowerTriangular)
    (hL₁ : ∀ i, L i i = 1) (hU : U.IsUpperTriangular) (hU₀ : U.det ≠ 0) :
    lowerFactor (L * U) = L := by
  ext i j
  have hne := leadingMinor_mul_upper_ne_zero hL hL₁ hU hU₀
    (show (j : ℕ) + 1 ≤ m from j.isLt)
  have hU' : (U.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt)).IsUpperTriangular :=
    fun a b hab => hU hab
  rw [lowerFactor_apply, div_eq_iff hne, leadingMinor_mul_upper hL hL₁ hU,
    submatrix_castLE_mul_upper L hU, det_mul, det_of_isUpperTriangular hU']
  congr 1
  rw [det_of_isLowerTriangular _ ?_, Fin.prod_univ_castSucc]
  · have hj : Fin.castLE j.isLt (Fin.last (j : ℕ)) = j := Fin.ext rfl
    rw [prod_eq_one, one_mul, submatrix_apply, Fin.snoc_last, hj]
    intro k _
    rw [submatrix_apply, Fin.snoc_castSucc]
    exact hL₁ _
  · intro a b hab
    have hab' : a < b := hab
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hab'.trans_le (Fin.le_last b)).ne
    rw [submatrix_apply, Fin.snoc_castSucc]
    exact hL (show Fin.castLE j.isLt.le a' < Fin.castLE j.isLt b from hab')

/-- The places at which an upper triangular matrix that stays upper triangular after conjugation
by the permutation matrix of `s` may be non-zero. -/
def stabilizerSet (s : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 ≤ p.2 ∧ s.symm p.1 ≤ s.symm p.2

theorem mem_stabilizerSet {s : Equiv.Perm (Fin m)} {p : Fin m × Fin m} :
    p ∈ stabilizerSet s ↔ p.1 ≤ p.2 ∧ s.symm p.1 ≤ s.symm p.2 := by
  simp [stabilizerSet]

/-- Conjugation by the permutation matrix of `s` renames rows and columns. -/
theorem permMatrix_mul_mul_symm_permMatrix (s : Equiv.Perm (Fin m))
    (b : Matrix (Fin m) (Fin m) K) :
    s.permMatrix K * b * Equiv.Perm.permMatrix K s.symm = b.submatrix s s := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rfl

theorem apply_eq_zero_of_isUpperTriangular_conj {s : Equiv.Perm (Fin m)}
    {b : Matrix (Fin m) (Fin m) K} (hb : b.IsUpperTriangular)
    (hb' : (s.permMatrix K * b * Equiv.Perm.permMatrix K s.symm).IsUpperTriangular) {i j : Fin m}
    (h : (i, j) ∉ stabilizerSet s) : b i j = 0 := by
  rw [mem_stabilizerSet, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact hb h
  · have := hb' (show s.symm j < s.symm i from h)
    rw [permMatrix_mul_mul_symm_permMatrix, submatrix_apply] at this
    simpa using this

theorem card_stabilizerSet_add (s : Equiv.Perm (Fin m)) :
    #(stabilizerSet s) + #(inversionSet s) = m + m * (m - 1) / 2 := by
  have hswap : #((inversionSet s.symm).image Prod.swap) = #(inversionSet s) := by
    rw [card_image_of_injective _ Prod.swap_injective, card_inversionSet_symm]
  have hdisj : Disjoint (stabilizerSet s) ((inversionSet s.symm).image Prod.swap) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
    exact (mem_stabilizerSet.1 hp).2.not_gt (mem_inversionSet.1 hq).2
  have hunion : stabilizerSet s ∪ (inversionSet s.symm).image Prod.swap =
      univ.filter fun p : Fin m × Fin m => ¬p.2 < p.1 := by
    ext ⟨i, j⟩
    simp only [mem_union, mem_stabilizerSet, mem_image, mem_inversionSet, mem_filter, mem_univ,
      true_and, not_lt]
    constructor
    · rintro (h | ⟨q, hq, hq'⟩)
      · exact h.1
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq'
        exact hq.1.le
    · intro h
      rcases le_or_gt (s.symm i) (s.symm j) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨(j, i), ⟨lt_of_le_of_ne h (fun e => h'.ne (congrArg s.symm e.symm)), h'⟩, rfl⟩
  rw [← hswap, ← card_union_of_disjoint hdisj, hunion]
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m × Fin m)))
    (fun p => p.2 < p.1)
  rw [card_filter_snd_lt_fst, card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have htwo : m * (m - 1) / 2 * 2 = m * (m - 1) := by
    rw [← sum_range_id, sum_range_id_mul_two]
  have hm : m * m = m * (m - 1) + m := by
    rcases m.eq_zero_or_pos with rfl | hpos
    · rfl
    · conv_rhs => rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  omega

end Matrix
