/-
The minors of the Pascal matrix.
-/
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Total positivity of the Pascal matrix

For strictly increasing `r` and `c` the minor of the binomial coefficients `C(c b, r a)` is
non-negative, and positive as soon as `r a ≤ c a` for every `a`.  Hence the matrix
`C(j, i) t ^ (j - i)` is, for `t > 0`, totally positive among upper triangular matrices
(`Matrix.IsTotallyPositiveUpperTriangular`), and so is its reflection in the antidiagonal.
-/

open Finset

namespace Matrix

/-- The matrix of binomial coefficients of two finite sequences. -/
def chooseMatrix {k : ℕ} (r c : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun b a => (Nat.choose (c b) (r a) : ℝ)

/-- The partial sums of a column of Pascal's triangle. -/
theorem sum_range_choose_col (r c : ℕ) :
    ∑ j ∈ range c, Nat.choose j r = Nat.choose c (r + 1) := by
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.succ_eq_add_one, add_comm]

/-- With a first row index `0` the minor is a sum of minors one step up Pascal's triangle. -/
theorem det_chooseMatrix_cons {k : ℕ} (r : Fin k → ℕ) {c : Fin (k + 1) → ℕ}
    (hc : StrictMono c) :
    (chooseMatrix (Fin.cons 0 fun a => r a + 1) c).det =
      ∑ J ∈ Fintype.piFinset fun b : Fin k => Ico (c b.castSucc) (c b.succ),
        (chooseMatrix r J).det := by
  set A := chooseMatrix (Fin.cons 0 fun a => r a + 1) c with hA
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    of (Fin.cons (A 0) fun i j => A i.succ j - A i.castSucc j)
  rw [det_eq_of_forall_row_eq_smul_add_pred (A := A) (B := B) (fun _ => 1) (fun j => by simp [B])
    (fun i j => by simp [B])]
  rw [det_succ_column_zero, sum_eq_single 0 (fun i _ hi => ?_) (by simp)]
  · have hB : B 0 0 = 1 := by simp [B, hA, chooseMatrix]
    rw [hB, Fin.val_zero, pow_zero, one_mul, one_mul]
    have hsub : B.submatrix (Fin.succAbove 0) Fin.succ = fun b =>
        ∑ j ∈ Ico (c b.castSucc) (c b.succ), fun a => (Nat.choose j (r a) : ℝ) := by
      funext b a
      rw [Finset.sum_apply]
      simp only [submatrix_apply, Fin.zero_succAbove, B, of_apply, Fin.cons_succ, hA,
        chooseMatrix]
      rw [sum_Ico_eq_sub _ (hc.monotone (Fin.castSucc_le_succ b)), ← sum_range_choose_col,
        ← sum_range_choose_col, Nat.cast_sum, Nat.cast_sum]
    rw [hsub]
    exact (detRowAlternating (R := ℝ) (n := Fin k)).toMultilinearMap.map_sum_finset
      (fun _ (j : ℕ) a => (Nat.choose j (r a) : ℝ)) _
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp [B, hA, chooseMatrix]

/-- Prefixing `0` to both sequences does not change the minor. -/
theorem det_chooseMatrix_cons_zero {k : ℕ} {r : Fin k → ℕ} (hr : ∀ a, 0 < r a) (c : Fin k → ℕ) :
    (chooseMatrix (Fin.cons 0 r) (Fin.cons 0 c)).det = (chooseMatrix r c).det := by
  rw [det_succ_row_zero, sum_eq_single 0 (fun j _ hj => ?_) (by simp)]
  · simp only [chooseMatrix, of_apply, Fin.cons_zero, Nat.choose_self, Nat.cast_one, Fin.val_zero,
      pow_zero, one_mul]
    exact congrArg det (by ext b a; simp)
  · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp [chooseMatrix, Nat.choose_eq_zero_of_lt (hr a)]

/-- The minors of Pascal's triangle are non-negative, and positive when `r a ≤ c a` for all `a`. -/
theorem det_chooseMatrix_nonneg_and_pos (N : ℕ) :
    ∀ {k : ℕ} {r c : Fin k → ℕ}, StrictMono r → StrictMono c → (∀ b, c b < N) →
      0 ≤ (chooseMatrix r c).det ∧ ((∀ a, r a ≤ c a) → 0 < (chooseMatrix r c).det) := by
  induction N with
  | zero =>
    intro k r c _ _ hN
    have : IsEmpty (Fin k) := ⟨fun b => Nat.not_lt_zero _ (hN b)⟩
    simp [det_isEmpty]
  | succ N ih =>
    have step : ∀ {k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}, StrictMono r → StrictMono c →
        (∀ b, c b ≤ N) → 0 ≤ (chooseMatrix (Fin.cons 0 fun a => r a + 1) c).det ∧
          ((∀ a, r a + 1 ≤ c a.succ) →
            0 < (chooseMatrix (Fin.cons 0 fun a => r a + 1) c).det) := by
      intro k r c hr hc hN
      rw [det_chooseMatrix_cons r hc]
      have hJ : ∀ J ∈ Fintype.piFinset fun b : Fin k => Ico (c b.castSucc) (c b.succ),
          StrictMono J ∧ ∀ b, J b < N := by
        intro J hJ
        have h := fun b => mem_Ico.1 (Fintype.mem_piFinset.1 hJ b)
        refine ⟨fun x y hxy => lt_of_lt_of_le (h x).2 (le_trans (hc.monotone ?_) (h y).1),
          fun b => lt_of_lt_of_le (h b).2 (hN _)⟩
        exact Fin.le_def.2 (by simpa using hxy)
      refine ⟨sum_nonneg fun J h => (ih hr (hJ J h).1 (hJ J h).2).1, fun hle => ?_⟩
      have hmem : (fun b => c b.succ - 1) ∈
          Fintype.piFinset fun b : Fin k => Ico (c b.castSucc) (c b.succ) :=
        Fintype.mem_piFinset.2 fun b => by
          have := hc (Fin.castSucc_lt_succ (i := b))
          simp only [mem_Ico]
          omega
      exact sum_pos' (fun J h => (ih hr (hJ J h).1 (hJ J h).2).1)
        ⟨_, hmem, (ih hr (hJ _ hmem).1 (hJ _ hmem).2).2 fun a => by have := hle a; omega⟩
    intro k r c hr hc hN
    rcases k with _ | k
    · simp
    by_cases h0 : r 0 = 0
    · have hpos : ∀ a : Fin k, 0 < r a.succ := fun a => h0 ▸ hr (Fin.succ_pos a)
      have e : r = Fin.cons 0 fun a => (r a.succ - 1) + 1 := by
        funext a
        refine Fin.cases h0 (fun a => ?_) a
        rw [Fin.cons_succ]
        exact (Nat.sub_add_cancel (hpos a)).symm
      have := step (r := fun a => r a.succ - 1) (c := c)
        (fun x y hxy => by
          show r x.succ - 1 < r y.succ - 1
          have := hr (Fin.succ_lt_succ_iff.2 hxy)
          have := hpos x
          omega) hc fun b => Nat.lt_succ_iff.1 (hN b)
      rw [← e] at this
      exact ⟨this.1, fun hle => this.2 fun a => by have := hle a.succ; have := hpos a; omega⟩
    have hr0 : ∀ a, 0 < r a := fun a =>
      lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (hr.monotone (Fin.zero_le a))
    by_cases hc0 : c 0 = 0
    · have hz : (chooseMatrix r c).det = 0 := det_eq_zero_of_row_eq_zero 0 fun a => by
        simp [chooseMatrix, hc0, Nat.choose_eq_zero_of_lt (hr0 a)]
      exact ⟨hz.ge, fun hle => absurd (hle 0) (by omega)⟩
    have e : r = fun a => (r a - 1) + 1 := funext fun a => (Nat.sub_add_cancel (hr0 a)).symm
    have hc' : StrictMono (Fin.cons 0 c : Fin (k + 2) → ℕ) :=
      Fin.strictMono_cons.2 ⟨fun a => lt_of_lt_of_le (Nat.pos_of_ne_zero hc0)
        (hc.monotone (Fin.zero_le a)), hc⟩
    have := step (r := fun a => r a - 1) (c := Fin.cons 0 c)
      (fun x y hxy => by
        show r x - 1 < r y - 1
        have := hr hxy
        have := hr0 x
        omega) hc' fun b => Fin.cases (Nat.zero_le N)
          (fun b => by rw [Fin.cons_succ]; exact Nat.lt_succ_iff.1 (hN b)) b
    rw [← e, det_chooseMatrix_cons_zero hr0] at this
    exact ⟨this.1, fun hle => this.2 fun a => by
      have := hle a
      have := hr0 a
      rw [Fin.cons_succ]
      omega⟩

/-- A minor of upper triangular matrices that is not identically zero has `r a ≤ c a`. -/
theorem le_of_det_submatrix_ne_zero {n : Type*} [LinearOrder n] {k : ℕ} {r c : Fin k → n}
    (hr : StrictMono r) (hc : StrictMono c) {B : Matrix n n ℝ} (hB : B.IsUpperTriangular)
    (h : (B.submatrix r c).det ≠ 0) (a : Fin k) : r a ≤ c a := by
  by_contra hlt
  rw [not_le] at hlt
  refine h ?_
  rw [det_apply]
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi, hσ⟩ : ∃ i, i ≤ a ∧ a ≤ σ i := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have := card_le_card_of_injOn σ (s := Iic a) (t := Iio a)
      (fun i hi => by simpa using hne i (by simpa using hi)) σ.injective.injOn
    simp at this
  rw [prod_eq_zero (mem_univ i), smul_zero]
  exact hB (lt_of_le_of_lt (hc.monotone hi) (lt_of_lt_of_le hlt (hr.monotone hσ)))

/-- The matrix `C(j, i) t ^ (j - i)`. -/
def pascalMatrix (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => (Nat.choose j i : ℝ) * t ^ ((j : ℕ) - i)

/-- The minors of the Pascal matrix at `t > 0` with `r a ≤ c a` are positive. -/
theorem det_submatrix_pascalMatrix_pos {n k : ℕ} {t : ℝ} (ht : 0 < t) {r c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) (hle : ∀ a, r a ≤ c a) :
    0 < ((pascalMatrix n t).submatrix r c).det := by
  have key : (pascalMatrix n t).submatrix r c =
      of fun a b => (t ^ (r a : ℕ))⁻¹ *
        (of fun a b => t ^ (c b : ℕ) *
          (chooseMatrix (fun a => (r a : ℕ)) fun b => (c b : ℕ))ᵀ a b) a b := by
    ext a b
    simp only [submatrix_apply, pascalMatrix, of_apply, transpose_apply, chooseMatrix]
    rcases le_or_gt (r a : ℕ) (c b) with h | h
    · rw [pow_sub₀ _ ht.ne' h]; ring
    · simp [Nat.choose_eq_zero_of_lt h]
  rw [key, det_mul_column, det_mul_row, det_transpose]
  refine mul_pos (prod_pos fun a _ =>
      by positivity) (mul_pos (prod_pos fun b _ => by positivity) ?_)
  exact (det_chooseMatrix_nonneg_and_pos n (fun _ _ h => hr h) (fun _ _ h => hc h)
    fun b => (c b).isLt).2 fun a => hle a

/-- The Pascal matrix at `t > 0` is totally positive among upper triangular matrices. -/
theorem isTotallyPositiveUpperTriangular_pascalMatrix (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (pascalMatrix n t).IsTotallyPositiveUpperTriangular :=
  ⟨fun i j hij => by simp [pascalMatrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)],
    fun _ _ _ hr hc ⟨_, hB, hd⟩ =>
      det_submatrix_pascalMatrix_pos ht hr hc (le_of_det_submatrix_ne_zero hr hc hB hd)⟩

/-- The reflection of the Pascal matrix in the antidiagonal is totally positive among upper
triangular matrices as well. -/
theorem isTotallyPositiveUpperTriangular_pascalMatrix_rev (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ((pascalMatrix n t).submatrix Fin.rev Fin.rev)ᵀ.IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun k r c hr hc ⟨B, hB, hd⟩ => ?_⟩
  · rw [transpose_apply, submatrix_apply, pascalMatrix, of_apply,
      Nat.choose_eq_zero_of_lt (show (i.rev : ℕ) < j.rev from Fin.rev_lt_rev.2 hij),
      Nat.cast_zero, zero_mul]
  have hle := le_of_det_submatrix_ne_zero hr hc hB hd
  have e : (((pascalMatrix n t).submatrix Fin.rev Fin.rev)ᵀ.submatrix r c) =
      ((pascalMatrix n t).submatrix (Fin.rev ∘ c ∘ Fin.rev) (Fin.rev ∘ r ∘ Fin.rev))ᵀ.submatrix
        Fin.revPerm Fin.revPerm := by
    ext a b
    simp
  rw [e, det_submatrix_equiv_self, det_transpose]
  exact det_submatrix_pascalMatrix_pos ht
    (fun x y h => Fin.rev_lt_rev.2 (hc (Fin.rev_lt_rev.2 h)))
    (fun x y h => Fin.rev_lt_rev.2 (hr (Fin.rev_lt_rev.2 h)))
    fun a => Fin.rev_le_rev.2 (hle _)

end Matrix
