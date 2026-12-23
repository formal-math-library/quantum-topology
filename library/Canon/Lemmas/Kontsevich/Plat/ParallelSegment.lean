import Canon.Lemmas.Kontsevich.Plat.ParallelWord
import Canon.Lemmas.Kontsevich.Plat.ParallelDatum
import Canon.Lemmas.Kontsevich.Plat.WordDatum

/-!
# The parallel strands of a closed braid against the word path of its plat word

The plat of the closed braid of a word `w` on `n` strands has `n` ascending strands, the mirror
images of the strands of the geometric braid of `w` run through upwards, and `n` descending
strands that stand still. It is compared here, at equal heights, with the path with slides of
the plat word of the reversed word, the ascending strands of both pushed to the negative and
the descending ones to the positive imaginary side: the differences of the positions of two
strands are never opposite in the two, so that the segment between them is a path of
configurations.

## Main statements

* `Kontsevich.Plat.IsAdmissible.conj_strand_sub_wordPath_ne`: two ascending strands.
* `Kontsevich.Plat.IsAdmissible.wordPath_platWord_odd_re_lt`: two descending strands of the word
  path keep the order of their real parts.
* `Kontsevich.Plat.abs_wordPath_im_lt`: the imaginary parts of a word path are smaller than any
  bound of the radii of its half turns.
* `Kontsevich.Plat.IsAdmissible.parallelDatum_sub_shift_wordDatum_ne`: the strands of the
  parallel datum of `w` with the linear clock and the strands of the shifted word datum of the
  plat word of the reversed word are never opposite.
-/

namespace Kontsevich.Plat

open Braid LinkInvariance StrandChord.Plat

variable {n : ℕ} {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}

/-- The imaginary part of a point of a path with slides is smaller than any strict bound of the
radii of the half turns. -/
theorem abs_wordPath_im_lt {N : ℕ} (x : Fin N → ℝ) {δ : Fin (N - 1) → ℝ} {c : ℝ} (hc : 0 < c)
    (hδ : ∀ p, 0 ≤ δ p) (hδc : ∀ p, δ p < c) (W : List (Fin (N - 1) × Bool)) (j : Fin N)
    (t : ℝ) : |(wordPath x δ W j t).im| < c := by
  have key : ∀ (W : List (Fin (N - 1) × Bool)) (k : Fin N) (s : ℝ),
      |(wordStrand x δ W k s).im| < c := by
    intro W
    induction W with
    | nil =>
      intro k s
      simpa using hc
    | cons a W ih =>
      intro k s
      rcases le_or_gt s 1 with hs | hs
      · rw [wordStrand_cons_of_le x δ a W k hs]
        exact (abs_letterMove_im_le x a (hδ a.1) k s).trans_lt (hδc a.1)
      · rw [wordStrand_cons_of_one_le x δ a W k hs.le]
        exact ih _ _
  exact key W _ _

/-- The permutation of the braid of the reversed word is the permutation of the strands of the
word. -/
theorem toPerm_reverse (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w.reverse)) = strandPerm w := by
  have h := strandPerm_eq_toPerm_inv w.reverse
  rw [strandPerm_reverse] at h
  exact (inv_injective h).symm

/-- **Two ascending strands.** At every height the difference of the mirror images of two
strands of the geometric braid of `w`, run through upwards between the heights `-1` and `1`,
and the difference of the strands from the corresponding even places in the word path of the
plat word of the reversed word are not opposite. -/
theorem IsAdmissible.conj_strand_sub_wordPath_ne (h : IsAdmissible x δ)
    (w : List (Fin (n - 1) × Bool)) {a a' : Fin n} (haa : a ≠ a') {j j' : Fin (2 * n)}
    (hj : j.val = 2 * a.val) (hj' : j'.val = 2 * a'.val) (t : ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α • ((starRingEnd ℂ) (strand w a (w.length * (1 + t) / 2)) -
        (starRingEnd ℂ) (strand w a' (w.length * (1 + t) / 2))) +
      β • (wordPath x δ (platWord w.reverse) j t - wordPath x δ (platWord w.reverse) j' t) ≠ 0 := by
  have hd : (w.length : ℝ) - w.length * (1 + t) / 2 = (1 - t) * w.length / 2 := by ring
  have hd' : (1 - t) * ((platWord w.reverse).length : ℝ) / 2 = 3 * ((1 - t) * w.length / 2) := by
    rw [length_platWord, List.length_reverse]
    push_cast
    ring
  rw [conj_strand, conj_strand, hd, wordPath, wordPath, hd']
  refine h.strand_sub_wordStrand_platWord_ne w.reverse ((strandPerm w).injective.ne haa) ?_ ?_ _
    hα hβ hαβ
  · rw [toPerm_platWord_even w.reverse a hj, toPerm_reverse]
  · rw [toPerm_platWord_even w.reverse a' hj', toPerm_reverse]

/-- **Two descending strands.** In the word path of a plat word the strands from two odd places
keep the order of their real parts. -/
theorem IsAdmissible.wordPath_platWord_odd_re_lt (h : IsAdmissible x δ)
    (v : List (Fin (n - 1) × Bool)) {j j' : Fin (2 * n)} (hj : j.val % 2 = 1)
    (hj' : j'.val % 2 = 1) (hlt : j.val < j'.val) (t : ℝ) :
    (wordPath x δ (platWord v) j t).re < (wordPath x δ (platWord v) j' t).re := by
  have hj2 := j'.isLt
  rw [wordPath, wordPath, toPerm_platWord_odd v hj, toPerm_platWord_odd v hj']
  have h1 := (h.wordStrand_platWord_odd_re_mem v hj ((1 - t) * (platWord v).length / 2)
    ⟨j.val + 1, by omega⟩).2 (Nat.lt_succ_self _)
  have h2 := (h.wordStrand_platWord_odd_re_mem v hj' ((1 - t) * (platWord v).length / 2) j').1
    le_rfl
  have h3 : x ⟨j.val + 1, by omega⟩ < x j' := h.strictMono (Fin.lt_def.2 (by simp only; omega))
  linarith

/-- **The parallel datum against the shifted word datum.** At every height the differences of
the positions of two strands in the parallel datum of the word `w` with the linear clock and in
the word datum of the plat word of the reversed word, with admissible parameters and shifted by
more than the radii of its half turns, are not opposite: no convex combination of the two
differences vanishes. -/
theorem IsAdmissible.parallelDatum_sub_shift_wordDatum_ne (h : IsAdmissible x δ)
    (w : List (Fin (n - 1) × Bool)) {c : ℝ} (hc : ∀ p, δ p < c) (t : ℝ) (j j' : Fin (2 * n))
    (hjj : j ≠ j') (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • ((parallelDatum w (linearClock w.length)).Z j t -
        (parallelDatum w (linearClock w.length)).Z j' t) +
      b • (((wordDatum x δ (platWord w.reverse)).shift c).Z j t -
        ((wordDatum x δ (platWord w.reverse)).shift c).Z j' t) ≠ 0 := by
  have hc0 : 0 < c := by
    have hj2 := j.isLt
    exact (h.pos ⟨0, by omega⟩).trans (hc _)
  have hδ : ∀ p, 0 ≤ δ p := fun p => (h.pos p).le
  -- it suffices to treat an ascending against a descending strand, and two strands of one kind
  -- in the order of their places
  have key : ∀ j j' : Fin (2 * n), (j.val % 2 = 0 ∧ j'.val % 2 = 1) ∨
      (j.val % 2 = j'.val % 2 ∧ j.val < j'.val) →
      a • ((parallelDatum w (linearClock w.length)).Z j t -
          (parallelDatum w (linearClock w.length)).Z j' t) +
        b • ((wordPath x δ (platWord w.reverse) j t + Datum.shiftVec c j) -
          (wordPath x δ (platWord w.reverse) j' t + Datum.shiftVec c j')) ≠ 0 := by
    intro j j' hcase
    rcases hcase with ⟨hj, hj'⟩ | ⟨hpar, hlt⟩
    · -- an ascending and a descending strand: imaginary parts
      have hj'0 : ¬j'.val % 2 = 0 := by omega
      have h1 := abs_le.1 (strand_abs_im_le w (slot j) (linearClock w.length t))
      have h2 := abs_lt.1 (abs_wordPath_im_lt x hc0 hδ hc (platWord w.reverse) j t)
      have h3 := abs_lt.1 (abs_wordPath_im_lt x hc0 hδ hc (platWord w.reverse) j' t)
      have hx : ((parallelDatum w (linearClock w.length)).x j').im = 2 := by
        change ((((slot j' : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 j').im = 2
        rw [Complex.add_im, Complex.natCast_im, shiftVec_im, if_neg hj'0, zero_add]
      rw [parallelDatum_Z_of_even w _ hj t, parallelDatum_Z_of_odd w _ hj' t]
      refine convex_ne_zero_of_im ?_ ha hb hab
      rw [Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.add_im, Complex.add_im, hx,
        Complex.conj_im, shiftVec_im, shiftVec_im, shiftVec_im, if_pos hj, if_pos hj,
        if_neg hj'0]
      exact mul_pos_of_neg_of_neg (by linarith [h1.1]) (by linarith [h2.2, h3.1])
    · rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
      · -- two ascending strands
        have hj' : j'.val % 2 = 0 := by omega
        have hs2 : Datum.shiftVec 2 j = Datum.shiftVec 2 j' := by
          unfold Datum.shiftVec
          rw [hj, hj']
        have hsc : Datum.shiftVec c j = Datum.shiftVec c j' := by
          unfold Datum.shiftVec
          rw [hj, hj']
        have hne : (slot j : Fin n) ≠ slot j' := fun he =>
          hlt.ne (congrArg Fin.val (eq_of_slot_eq_of_mod_two_eq he hpar))
        rw [parallelDatum_Z_of_even w _ hj t, parallelDatum_Z_of_even w _ hj' t, hs2, hsc,
          add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
        exact h.conj_strand_sub_wordPath_ne w hne
          (show j.val = 2 * (j.val / 2) by omega) (show j'.val = 2 * (j'.val / 2) by omega) t
          ha hb hab
      · -- two descending strands: real parts
        have hj' : j'.val % 2 = 1 := by omega
        have h1 : (((slot j : Fin n) : ℕ) : ℝ) < ((slot j' : Fin n) : ℕ) := by
          have : j.val / 2 < j'.val / 2 := by omega
          exact_mod_cast this
        have h2 := h.wordPath_platWord_odd_re_lt w.reverse hj hj' hlt t
        rw [parallelDatum_Z_of_odd w _ hj t, parallelDatum_Z_of_odd w _ hj' t]
        refine convex_ne_zero_of_re ?_ ha hb hab
        rw [Complex.sub_re, Complex.sub_re, parallelDatum_x_re, parallelDatum_x_re,
          Complex.add_re, Complex.add_re, Datum.shiftVec_re, Datum.shiftVec_re, add_zero,
          add_zero]
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  change a • ((parallelDatum w (linearClock w.length)).Z j t -
      (parallelDatum w (linearClock w.length)).Z j' t) +
    b • ((wordPath x δ (platWord w.reverse) j t + Datum.shiftVec c j) -
      (wordPath x δ (platWord w.reverse) j' t + Datum.shiftVec c j')) ≠ 0
  have hv : j.val ≠ j'.val := Fin.val_ne_of_ne hjj
  by_cases hcase : (j.val % 2 = 0 ∧ j'.val % 2 = 1) ∨ (j.val % 2 = j'.val % 2 ∧ j.val < j'.val)
  · exact key j j' hcase
  · have hcase' : (j'.val % 2 = 0 ∧ j.val % 2 = 1) ∨
        (j'.val % 2 = j.val % 2 ∧ j'.val < j.val) := by omega
    have h0 := key j' j hcase'
    intro hz
    apply h0
    rw [← neg_sub ((parallelDatum w (linearClock w.length)).Z j t),
      ← neg_sub (wordPath x δ (platWord w.reverse) j t + Datum.shiftVec c j), smul_neg, smul_neg,
      ← neg_add, hz, neg_zero]

end Kontsevich.Plat
