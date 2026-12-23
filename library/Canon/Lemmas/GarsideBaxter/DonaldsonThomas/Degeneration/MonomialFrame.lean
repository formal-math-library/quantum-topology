import Canon.Lemmas.FockGoncharov.FrameDeterminant
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.LeadingTerm

/-!
# Minors of a frame of monomials

Let the entry at `(r, l)` of a matrix be a sign times `t ^ φ r l`.  If the exponents satisfy the
strict Monge inequality, every minor on consecutive rows and the first columns is led by its
diagonal as `t` tends to zero.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.monomialMatrix`: the matrix of monomials.
* `GarsideBaxter.DonaldsonThomas.IsMonge`: the strict inequality.

## Main statements

* `GarsideBaxter.DonaldsonThomas.leads_frameMinor`: a minor against the standard and the opposite
  frame.
* `GarsideBaxter.DonaldsonThomas.exists_monomialFrame`: for small `t` the matrix is a frame.
-/

open Filter Topology Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- The matrix with the entries `s r * t ^ φ r l`. -/
noncomputable def monomialMatrix (φ : ℕ → ℕ → ℤ) (s : ℕ → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r l => s r * t ^ φ r l

/-- The strict Monge inequality for the exponents of the first `m` rows and `n` columns: the
diagonal of every square is smaller than the antidiagonal. -/
def IsMonge (m n : ℕ) (φ : ℕ → ℕ → ℤ) : Prop :=
  ∀ r r' l l', r < r' → r' < m → l < l' → l' < n → φ r l + φ r' l' < φ r l' + φ r' l

/-- The Monge inequality on fewer columns. -/
theorem IsMonge.mono {n n' : ℕ} {φ : ℕ → ℕ → ℤ} (h : IsMonge m n φ) (hn : n' ≤ n) :
    IsMonge m n' φ :=
  fun r r' l l' h1 h2 h3 h4 => h r r' l l' h1 h2 h3 (h4.trans_le hn)

/-- The members of three lists of columns, one after the other. -/
theorem getD_append_three (A B C : Matrix (Fin m) (Fin m) ℝ) {a b c i : ℕ} (hi : i < a + b + c) :
    (prefixCols A a ++ (prefixCols B b ++ prefixCols C c)).getD i 0 =
      if i < a then colVec A i else if i < a + b then colVec B (i - a)
      else colVec C (i - a - b) := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simpa using h1), ← List.getD_eq_getElem?_getD,
      prefixCols_getD _ h1]
  · rw [List.getElem?_append_right (by simpa using not_lt.1 h1),
      List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD, length_prefixCols,
      prefixCols_getD _ (by omega)]
  · rw [List.getElem?_append_right (by simpa using not_lt.1 h1),
      List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD,
      length_prefixCols, length_prefixCols, prefixCols_getD _ (by omega)]

/-- The reversal of the coordinates from the `n`-th on. -/
def segmentRev (m n : ℕ) : Equiv.Perm (Fin m) :=
  Function.Involutive.toPerm
    (fun i => if h : (i : ℕ) < n then i else
      ⟨n + (m - 1 - i), by have := i.isLt; omega⟩)
    fun i => by
      have := i.isLt
      by_cases h : (i : ℕ) < n
      · simp [h]
      · simp only [h, dite_false, Nat.not_lt.2 (Nat.le_add_right n _)]
        exact Fin.ext (by simp only; omega)

/-- The values of the reversal of a segment. -/
theorem segmentRev_apply (n : ℕ) (i : Fin m) :
    ((segmentRev m n i : Fin m) : ℕ) = if (i : ℕ) < n then (i : ℕ) else n + (m - 1 - i) := by
  by_cases h : (i : ℕ) < n <;> simp [segmentRev, Function.Involutive.toPerm, h]

/-- The sign of the reversal of a segment, as a real number. -/
noncomputable def segmentSign (m n : ℕ) : ℝ :=
  ((Equiv.Perm.sign (segmentRev m n) : ℤ) : ℝ)

/-- The sign is not zero. -/
theorem segmentSign_ne_zero (m n : ℕ) : segmentSign m n ≠ 0 := by
  rw [segmentSign, Int.cast_ne_zero]
  exact Units.ne_zero _

/-- **A minor of monomials against the standard and the opposite frame.** -/
theorem leads_frameMinor {φ : ℕ → ℕ → ℤ} (s : ℕ → ℝ) {a b c : ℕ} (h : a + b + c = m)
    (hφ : IsMonge m b φ) :
    Leads (fun t => rowsDet (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) a ++
        (prefixCols (monomialMatrix φ s t) b ++
          prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) c)))
      (∑ l ∈ Finset.range b, φ (a + l) l)
      (segmentSign m (a + b) * ∏ l ∈ Finset.range b, s (a + l)) := by
  set p : Fin m → Fin m → Prop := fun r i =>
    (a ≤ (i : ℕ) ∧ (i : ℕ) < a + b) ∨ r = segmentRev m (a + b) i
  set e : Fin m → Fin m → ℤ := fun r i =>
    if a ≤ (i : ℕ) ∧ (i : ℕ) < a + b then φ r (i - a) else 0 with he
  set κ : Fin m → Fin m → ℝ := fun r i =>
    if a ≤ (i : ℕ) ∧ (i : ℕ) < a + b then s r else 1 with hκ
  set M : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t =>
    (rowsMatrix (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) a ++
      (prefixCols (monomialMatrix φ s t) b ++
        prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) c)))ᵀ with hM
  have hentry : ∀ t (r i : Fin m), M t r i =
      if a ≤ (i : ℕ) ∧ (i : ℕ) < a + b then s r * t ^ φ r (i - a)
      else if r = segmentRev m (a + b) i then 1 else 0 := by
    intro t r i
    have hi := i.isLt
    simp only [hM, Matrix.transpose_apply, rowsMatrix, Matrix.of_apply]
    rw [getD_append_three _ _ _ (by omega)]
    have hseg := segmentRev_apply (a + b) i
    split_ifs with h1 h2 h3 h4 <;> try omega
    · rw [colVec, dif_pos (by omega)]
      simp only [Matrix.transpose_apply, Matrix.one_apply]
      rw [if_pos (Fin.ext (by simp only; rw [‹r = _›, hseg, if_pos (by omega)]))]
    · rw [colVec, dif_pos (by omega)]
      simp only [Matrix.transpose_apply, Matrix.one_apply]
      rw [if_neg fun hr => h3 (Fin.ext (by rw [hseg, if_pos (by omega), hr]))]
    all_goals rw [colVec, dif_pos (by omega)]
    · simp [monomialMatrix]
    all_goals simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    · rw [if_pos (Fin.ext (by
        rw [‹r = _›, hseg, if_neg (by omega), Fin.val_rev]; simp only; omega))]
    · rw [if_neg fun hr => by
        refine ‹¬r = _› (Fin.ext ?_)
        rw [hr, hseg, if_neg (by omega), Fin.val_rev]
        simp only
        omega]
  have h₀ : ∀ i, p (segmentRev m (a + b) i) i := fun i => Or.inr rfl
  have hl := leads_det p e κ (segmentRev m (a + b)) h₀ ?_ M ?_ ?_
  · have hexp : ∑ i, e (segmentRev m (a + b) i) i = ∑ l ∈ Finset.range b, φ (a + l) l := by
      have : ∀ i : Fin m, e (segmentRev m (a + b) i) i =
          (fun k : ℕ => if a ≤ k ∧ k < a + b then φ k (k - a) else 0) i := fun i => by
        simp only [he]
        split_ifs with hi
        · rw [segmentRev_apply, if_pos (by omega)]
        · rfl
      rw [Finset.sum_congr rfl fun i _ => this i, Fin.sum_univ_eq_sum_range
        (fun k : ℕ => if a ≤ k ∧ k < a + b then φ k (k - a) else 0), ← h, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_eq_zero fun k hk => if_neg (by
          have := Finset.mem_range.1 hk; omega), zero_add, Finset.sum_eq_zero
          (s := Finset.range c) fun k _ => if_neg (by omega), add_zero]
      exact Finset.sum_congr rfl fun k hk => by
        have := Finset.mem_range.1 hk
        rw [if_pos (by omega), Nat.add_sub_cancel_left]
    have hcoef : ∏ i, κ (segmentRev m (a + b) i) i = ∏ l ∈ Finset.range b, s (a + l) := by
      have : ∀ i : Fin m, κ (segmentRev m (a + b) i) i =
          (fun k : ℕ => if a ≤ k ∧ k < a + b then s k else 1) i := fun i => by
        simp only [hκ]
        split_ifs with hi
        · rw [segmentRev_apply, if_pos (by omega)]
        · rfl
      rw [Finset.prod_congr rfl fun i _ => this i, Fin.prod_univ_eq_prod_range
        (fun k : ℕ => if a ≤ k ∧ k < a + b then s k else 1), ← h, Finset.prod_range_add,
        Finset.prod_range_add, Finset.prod_eq_one fun k hk => if_neg (by
          have := Finset.mem_range.1 hk; omega), one_mul, Finset.prod_eq_one
          (s := Finset.range c) fun k _ => if_neg (by omega), mul_one]
      exact Finset.prod_congr rfl fun k hk => by
        have := Finset.mem_range.1 hk
        rw [if_pos (by omega)]
    rw [hexp, hcoef] at hl
    exact hl.congr' <| Eventually.of_forall fun t => by
      simp only [hM, Matrix.det_transpose]
      rfl
  · intro σ hσ i j hij hj hlt hlt' _
    have hmid : ∀ k, σ k ≠ segmentRev m (a + b) k → a ≤ (k : ℕ) ∧ (k : ℕ) < a + b := fun k hk =>
      (hσ k).resolve_right hk
    have hi := hmid i hlt.ne'
    have hj' := hmid j (hj ▸ hlt'.ne)
    refine ⟨Or.inl hj', ?_⟩
    simp only [he, if_pos hi, if_pos hj', hj]
    rw [Fin.lt_def, segmentRev_apply, if_pos hi.2] at hlt hlt'
    rw [segmentRev_apply, if_pos hj'.2] at hlt'
    rw [segmentRev_apply, if_pos hi.2]
    linarith [hφ i (σ i) (i - a) (j - a) hlt (σ i).isLt (by omega) (by omega)]
  · intro t _ r i hp
    rw [hentry]
    simp only [he, hκ]
    split_ifs with h1 h2
    · rfl
    · simp
    · exact absurd (hp.resolve_left h1) h2
  · intro t _ r i hp
    rw [not_or] at hp
    rw [hentry, if_neg hp.1, if_neg hp.2]

/-- For small `t` a matrix of monomials with the strict inequality is invertible. -/
theorem exists_monomialFrame (φ : ℕ → ℕ → ℤ) (hφ : IsMonge m m φ) (s : ℕ → ℝ)
    (hs : ∀ r, s r ≠ 0) :
    ∃ g : ℝ → GL (Fin m) ℝ, ∀ᶠ t in 𝓝[>] 0,
      (g t : Matrix (Fin m) (Fin m) ℝ) = monomialMatrix φ s t := by
  classical
  refine ⟨fun t => if h : (monomialMatrix φ s t).det ≠ 0 then
    GeneralLinearGroup.mkOfDetNeZero _ h else 1, ?_⟩
  have hl := leads_frameMinor (a := 0) (b := m) (c := 0) s (by omega) hφ
  filter_upwards [hl.eventually_ne_zero (mul_ne_zero (segmentSign_ne_zero _ _)
    (Finset.prod_ne_zero_iff.2 fun l _ => hs _))] with t ht
  have hdet : (monomialMatrix φ s t : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 := by
    refine fun h0 => ht ?_
    rw [← Matrix.det_transpose] at h0
    rw [← h0]
    simp only [rowsDet, prefixCols_zero, List.nil_append, List.append_nil]
    congr 1
    ext i j
    simp only [rowsMatrix, Matrix.of_apply]
    rw [prefixCols_getD _ i.isLt, colVec, dif_pos i.isLt]
  simp only [dif_pos hdet]
  rfl

end GarsideBaxter.DonaldsonThomas
