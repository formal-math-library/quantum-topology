import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity

/-!
# The corner minors of a totally positive unitriangular matrix

For a totally positive unitriangular matrix `w` the minor on the first `n + 1` rows and the last
`n + 1` columns is at most `w n (n + 1)` times the one where the last row is moved one step down.
The quotient of the two minors on `n + 1` consecutive columns does not grow when these columns
move to the right, and at the columns `1, …, n + 1` it is at most `w n (n + 1)`.

## Main statement

* `GarsideBaxter.HigherTeichmuller.cornerMinor_le`: the inequality.
-/

open Matrix
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The indices `t, t + 1, …, t + k - 1`. -/
def window (k t : ℕ) (h : t + k ≤ m) : Fin k → Fin m :=
  fun i => ⟨t + i, by omega⟩

/-- A window of consecutive indices is increasing. -/
theorem strictMono_window {k t : ℕ} (h : t + k ≤ m) : StrictMono (window k t h) := fun i j hij => by
  simp only [window, Fin.lt_def] at hij ⊢
  omega

/-- The first `n` indices and the index `n + 1`. -/
def raisedRows (n : ℕ) (h : n + 2 ≤ m) : Fin (n + 1) → Fin m :=
  fun i => ⟨if (i : ℕ) < n then i else n + 1, by split_ifs <;> omega⟩

/-- The raised rows are increasing. -/
theorem strictMono_raisedRows {n : ℕ} (h : n + 2 ≤ m) : StrictMono (raisedRows n h) :=
  fun i j hij => by
    simp only [raisedRows, Fin.lt_def] at hij ⊢
    have := j.2
    split_ifs <;> omega

/-- The minor with the rows of `r` and the consecutive columns from `t`. -/
def windowMinor (w : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} (r : Fin k → Fin m) (t : ℕ)
    (h : t + k ≤ m) : ℝ :=
  (w.submatrix r (window k t h)).det

variable {w : Matrix (Fin m) (Fin m) ℝ}

/-- Moving the last row to the top changes a minor by a sign. -/
theorem det_submatrix_cons_last {k : ℕ} (w : Matrix (Fin m) (Fin m) ℝ)
    (r c : Fin (k + 1) → Fin m) :
    (w.submatrix (Fin.cons (r (Fin.last k)) (r ∘ (Fin.last k).succAbove)) c).det =
      (-1) ^ k * (w.submatrix r c).det := by
  have h := det_submatrix_cons_succAbove (wᵀ.submatrix c id) r (Fin.last k)
  rw [← det_transpose, ← det_transpose (w.submatrix r c)]
  simpa [submatrix_submatrix, transpose_submatrix, Fin.val_last] using h

/-- **The three-term relation of two neighbouring windows.** -/
theorem windowMinor_mul_sub {n t : ℕ} (h : t + (n + 2) ≤ m) :
    windowMinor w (window (n + 1) 0 (by omega)) t (by omega) *
          windowMinor w (raisedRows n (by omega)) (t + 1) (by omega) -
        windowMinor w (window (n + 1) 0 (by omega)) (t + 1) (by omega) *
          windowMinor w (raisedRows n (by omega)) t (by omega) =
      windowMinor w (window n 0 (by omega)) (t + 1) (by omega) *
        windowMinor w (window (n + 2) 0 (by omega)) t (by omega) := by
  set R1 := window (n + 1) 0 (show 0 + (n + 1) ≤ m by omega)
  set R2 := raisedRows n (show n + 2 ≤ m by omega)
  set R0 := window n 0 (show 0 + n ≤ m by omega)
  set RX := window (n + 2) 0 (show 0 + (n + 2) ≤ m by omega)
  set C := window (n + 2) t h
  -- rows rotated by one place and a further column that is a unit vector
  set r' : Fin (n + 2) → Fin m := Fin.cons (RX (Fin.last (n + 1))) R1
  set A : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ := Matrix.of fun i =>
    Fin.cons (α := fun _ => ℝ) (w (r' i) (C 0))
      (Fin.cons (α := fun _ => ℝ) (if i = Fin.last (n + 1) then 1 else 0)
        fun l => w (r' i) (C l.succ))
  have hA0 : ∀ i, A i 0 = w (r' i) (C 0) := fun i => rfl
  have hA1 : ∀ i, A i 1 = if i = Fin.last (n + 1) then 1 else 0 := fun i => rfl
  have hA2 : ∀ i l, A i (Fin.succ (Fin.succ l)) = w (r' i) (C l.succ) := fun i l => rfl
  have hrR1 : r' ∘ Fin.succ = R1 := funext fun i => by simp [r']
  -- the rows of the raised minor
  have hR2' : r' ∘ Fin.castSucc = Fin.cons (R2 (Fin.last n)) (R2 ∘ (Fin.last n).succAbove) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [r', R2, RX, window, raisedRows]
    | succ i =>
      simp [r', R1, R2, window, raisedRows, Fin.succAbove_last, Fin.castSucc_succ]
  have key := det_three_term A (0 : Fin (n + 1))
  have e1 : (A.submatrix id (Fin.succAbove (Fin.succ (Fin.castSucc (0 : Fin (n + 1)))))).det =
      (-1) ^ (n + 1) * windowMinor w RX t h := by
    have : A.submatrix id (Fin.succAbove (Fin.succ (Fin.castSucc (0 : Fin (n + 1))))) =
        w.submatrix (Fin.cons (RX (Fin.last (n + 1))) (RX ∘ (Fin.last (n + 1)).succAbove)) C := by
      ext i j
      have hr : (Fin.cons (RX (Fin.last (n + 1))) (RX ∘ (Fin.last (n + 1)).succAbove) :
          Fin (n + 2) → Fin m) i = r' i := by
        cases i using Fin.cases <;> simp [r', R1, RX, window, Fin.succAbove_last]
      rw [submatrix_apply, submatrix_apply, hr]
      cases j using Fin.cases with
      | zero => simp [hA0]
      | succ j => simp [hA2]
    rw [this, det_submatrix_cons_last, windowMinor]
  have e2 : (A.submatrix Fin.succ fun l : Fin (n + 1) => l.castSucc.succ).det =
      (-1) ^ n * windowMinor w R0 (t + 1) (by omega) := by
    rw [det_succ_column _ 0, Finset.sum_eq_single (Fin.last n)]
    · rw [submatrix_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, hA1,
        if_pos (Fin.succ_last n), mul_one, Fin.val_zero, add_zero, Fin.val_last, windowMinor,
        submatrix_submatrix]
      congr 2
      ext i j
      simp only [submatrix_apply, Function.comp_apply, Fin.succAbove_zero, Fin.castSucc_succ, hA2]
      congr 1 <;> simp [r', R1, R0, C, window, Fin.succAbove_last, Fin.ext_iff]
      omega
    · intro j _ hj
      rw [submatrix_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, hA1,
        if_neg fun e => hj (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm)), mul_zero,
        zero_mul]
    · simp
  have e3 : (A.submatrix id Fin.succ).det = -windowMinor w R2 (t + 1) (by omega) := by
    rw [det_succ_column _ 0, Finset.sum_eq_single (Fin.last (n + 1))]
    · rw [submatrix_apply, Fin.succ_zero_eq_one, id_eq, hA1, if_pos rfl, mul_one, Fin.val_zero,
        add_zero, Fin.val_last, Fin.succAbove_last, Fin.succAbove_zero, submatrix_submatrix]
      have : A.submatrix (id ∘ Fin.castSucc) (Fin.succ ∘ Fin.succ) =
          w.submatrix (r' ∘ Fin.castSucc) (window (n + 1) (t + 1) (by omega)) := by
        ext i j
        simp only [submatrix_apply, Function.comp_apply, id_eq, hA2]
        congr 1
        simp [C, window, Fin.ext_iff]
        omega
      rw [this, hR2', det_submatrix_cons_last, windowMinor, ← mul_assoc, ← pow_add,
        show n + 1 + n = 2 * n + 1 by ring, pow_add, pow_mul]
      simp
    · intro j _ hj
      rw [submatrix_apply, Fin.succ_zero_eq_one, id_eq, hA1, if_neg hj, mul_zero, zero_mul]
    · simp
  have e4 : (A.submatrix Fin.succ (Fin.cons 0 fun l : Fin n =>
      ((0 : Fin (n + 1)).succAbove l).castSucc.succ)).det = windowMinor w R1 t (by omega) := by
    rw [windowMinor]
    congr 1
    ext i j
    cases j using Fin.cases with
    | zero => simp [hA0, r', C, window]
    | succ j =>
      simp only [submatrix_apply, Fin.cons_succ, Fin.succAbove_zero, Fin.castSucc_succ, hA2]
      congr 1
  have e5 : (A.submatrix id Fin.castSucc).det = windowMinor w R2 t (by omega) := by
    rw [det_succ_column _ 1, Finset.sum_eq_single (Fin.last (n + 1))]
    · rw [submatrix_apply, show Fin.castSucc (1 : Fin (n + 2)) = 1 from rfl, id_eq, hA1, if_pos rfl,
        mul_one, Fin.val_one, Fin.val_last, Fin.succAbove_last, submatrix_submatrix]
      have : A.submatrix (id ∘ Fin.castSucc) (Fin.castSucc ∘ (1 : Fin (n + 2)).succAbove) =
          w.submatrix (r' ∘ Fin.castSucc) (window (n + 1) t (by omega)) := by
        ext i j
        simp only [submatrix_apply, Function.comp_apply, id_eq]
        cases j using Fin.cases with
        | zero => simp [hA0, C, window]
        | succ j =>
          have hj : Fin.castSucc ((1 : Fin (n + 2)).succAbove j.succ) = j.castSucc.succ.succ :=
            Fin.ext (by simp [Fin.succAbove, Fin.lt_def])
          rw [hj, hA2]
          congr 1
      rw [this, hR2', det_submatrix_cons_last, windowMinor, ← mul_assoc, ← pow_add,
        show n + 1 + 1 + n = 2 * (n + 1) by ring, pow_mul]
      simp
    · intro j _ hj
      rw [submatrix_apply, show Fin.castSucc (1 : Fin (n + 2)) = 1 from rfl, id_eq, hA1, if_neg hj,
        mul_zero, zero_mul]
    · simp
  have e6 : (A.submatrix Fin.succ (Fin.snoc (fun l : Fin n =>
      ((0 : Fin (n + 1)).succAbove l).castSucc.succ) (Fin.last (n + 2)))).det =
      windowMinor w R1 (t + 1) (by omega) := by
    rw [windowMinor]
    congr 1
    ext i j
    cases j using Fin.lastCases with
    | last =>
      rw [submatrix_apply, submatrix_apply, Fin.snoc_last,
        show Fin.last (n + 2) = (Fin.last n).succ.succ from rfl, hA2]
      congr 1
      simp [C, window, Fin.ext_iff]
      omega
    | cast j =>
      simp only [submatrix_apply, Fin.snoc_castSucc, Fin.succAbove_zero, Fin.castSucc_succ, hA2]
      congr 1
      simp [C, window, Fin.ext_iff]
      omega
  rw [e1, e2, e3, e4, e5, e6] at key
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination key + windowMinor w RX t h * windowMinor w R0 (t + 1) (by omega) * hsq

/-- The base case: the window at the columns `1, …, n + 1`. -/
theorem windowMinor_one_le (hw : w.IsTotallyPositiveUpperTriangular) (hw1 : ∀ i, w i i = 1)
    {n : ℕ} (h : n + 2 ≤ m) :
    windowMinor w (window (n + 1) 0 (by omega)) 1 (by omega) ≤
      w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ *
        windowMinor w (raisedRows n h) 1 (by omega) := by
  set p : Fin m := ⟨n, by omega⟩
  set q : Fin m := ⟨n + 1, by omega⟩
  have hlow : ∀ {a b : ℕ} (ha : a < m) (hb : b < m), b < a → w ⟨a, ha⟩ ⟨b, hb⟩ = 0 :=
    fun ha hb hab => hw.1 (show id (⟨_, hb⟩ : Fin m) < id ⟨_, ha⟩ from hab)
  -- the last row of the raised minor is the unit vector at the last column
  have hR : windowMinor w (raisedRows n h) 1 (by omega) =
      windowMinor w (window n 0 (by omega)) 1 (by omega) := by
    rw [windowMinor, det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have e : w (raisedRows n h (Fin.last n)) (window (n + 1) 1 (by omega) (Fin.last n)) = 1 := by
        convert hw1 q using 2 <;> simp [raisedRows, window, q, add_comm]
      rw [submatrix_apply, e, Fin.succAbove_last, submatrix_submatrix, windowMinor]
      simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      congr 1
      ext i j
      simp only [submatrix_apply, Function.comp_apply]
      congr 1
      all_goals simp [raisedRows, window]
    · intro j _ hj
      have hjn : (j : ℕ) < n := Fin.val_lt_last hj
      rw [submatrix_apply]
      simp only [raisedRows, window, Fin.val_last, lt_irrefl, if_false]
      rw [hlow _ _ (by omega), mul_zero, zero_mul]
    · simp
  rw [hR, windowMinor, det_succ_row _ (Fin.last n)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [windowMinor, window, p, q]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_]
  · have e₁ : w (window (k + 1 + 1) 0 (by omega) (Fin.last (k + 1)))
        (window (k + 1 + 1) 1 (by omega) (Fin.last k).castSucc) = 1 := by
      convert hw1 p using 2 <;> simp [window, p, add_comm]
    have e₂ : w (window (k + 1 + 1) 0 (by omega) (Fin.last (k + 1)))
        (window (k + 1 + 1) 1 (by omega) (Fin.last (k + 1))) = w p q := by
      congr 1 <;> simp [window, p, q, add_comm]
    rw [submatrix_apply, submatrix_apply, e₁, e₂, zero_add]
    have hnonneg : 0 ≤ ((w.submatrix (window (k + 1 + 1) 0 (by omega))
        (window (k + 1 + 1) 1 (by omega))).submatrix (Fin.last (k + 1)).succAbove
          (Fin.last k).castSucc.succAbove).det := by
      rw [submatrix_submatrix]
      exact minor_nonneg hw ((strictMono_window _).comp (Fin.strictMono_succAbove _))
        ((strictMono_window _).comp (Fin.strictMono_succAbove _))
    have hlast : ((w.submatrix (window (k + 1 + 1) 0 (by omega))
        (window (k + 1 + 1) 1 (by omega))).submatrix (Fin.last (k + 1)).succAbove
          (Fin.last (k + 1)).succAbove).det =
        windowMinor w (window (k + 1) 0 (by omega)) 1 (by omega) := by
      rw [submatrix_submatrix, windowMinor]
      congr 1
      ext i j
      simp only [submatrix_apply, Function.comp_apply]
      congr 1
      all_goals simp [window, Fin.succAbove_last]
    rw [hlast]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [show k + 1 + k = 2 * k + 1 by ring, show k + 1 + (k + 1) = 2 * (k + 1) by ring]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, mul_one]
    linarith
  · rw [submatrix_apply]
    simp only [window, Fin.val_last, Fin.val_castSucc]
    rw [hlow _ _ (by omega), mul_zero, zero_mul]

/-- Positive minors on windows that the triangle allows. -/
theorem windowMinor_pos (hw : w.IsTotallyPositiveUpperTriangular) {k t : ℕ} (h : t + k ≤ m)
    {r : Fin k → Fin m} (hr : StrictMono r) (hrt : ∀ i, (r i : ℕ) ≤ t + i) :
    0 < windowMinor w r t h :=
  minor_pos hw hr (strictMono_window h) fun i => Fin.le_def.2 (hrt i)

/-- The inequality at every window to the right of the first column. -/
theorem windowMinor_le (hw : w.IsTotallyPositiveUpperTriangular) (hw1 : ∀ i, w i i = 1)
    {n : ℕ} (hn : n + 2 ≤ m) :
    ∀ (j : ℕ) (h : j + 1 + (n + 1) ≤ m),
      windowMinor w (window (n + 1) 0 (by omega)) (j + 1) h ≤
        w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ * windowMinor w (raisedRows n hn) (j + 1) h := by
  intro j
  induction j with
  | zero => exact fun _ => windowMinor_one_le hw hw1 hn
  | succ j ih =>
    intro h
    have hrel := windowMinor_mul_sub (w := w) (n := n) (t := j + 1) (by omega)
    have hih := ih (by omega)
    have h0 : (0 : ℝ) ≤ windowMinor w (window n 0 (by omega)) (j + 1 + 1) (by omega) *
        windowMinor w (window (n + 2) 0 (by omega)) (j + 1) (by omega) :=
      mul_nonneg (minor_nonneg hw (strictMono_window _) (strictMono_window _))
        (minor_nonneg hw (strictMono_window _) (strictMono_window _))
    have hpos : 0 < windowMinor w (raisedRows n hn) (j + 1) (by omega) :=
      windowMinor_pos hw _ (strictMono_raisedRows hn) fun i => by
        simp only [raisedRows]
        have := i.2
        split_ifs <;> omega
    have hR : 0 ≤ windowMinor w (raisedRows n hn) (j + 1 + 1) (by omega) :=
      minor_nonneg hw (strictMono_raisedRows hn) (strictMono_window _)
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

/-- **The corner minor against the raised one.** -/
theorem cornerMinor_le (hw : w.IsTotallyPositiveUpperTriangular) (hw1 : ∀ i, w i i = 1)
    {n : ℕ} (hn : n + 2 ≤ m) :
    windowMinor w (window (n + 1) 0 (by omega)) (m - (n + 1)) (by omega) ≤
      w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ *
        windowMinor w (raisedRows n hn) (m - (n + 1)) (by omega) := by
  have h := windowMinor_le hw hw1 hn (m - (n + 2)) (by omega)
  simp only [show m - (n + 2) + 1 = m - (n + 1) by omega] at h
  exact h

end GarsideBaxter.HigherTeichmuller
