/-
The thin regions between the circles of a thin triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossRegion
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossValues
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# Thin regions

The circles of a thin triple of small height are near the cross of the lower and the upper circle.
A point strictly between the lower circle and the thin one, away from the upper one, is on none of
them and near the lower circle.

## Main results

* `FurtherProofs.NeckTriangles.crossFunction_le_of_mem_thinTriple`: the circles are near the
  cross.
* `FurtherProofs.NeckTriangles.proj_notMem_thinTriple`: the points between them.
-/

open Set Metric HeegaardFloer

open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle FloerAnalysis.Pinch

variable {h : ℝ}

/-- The height vanishes at the zeros of the cosine alone. -/
theorem thinHeight_eq_zero_iff {θ : ℝ} : thinHeight θ = 0 ↔ Real.cos θ = 0 := by
  rw [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two]

/-- A point over a circle of the triple has one of three positions. -/
theorem mem_thinTriple_iff {i : Fin 3} {w : ℂ} (hw : AngleTorus.proj w ∈ range (thinTriple h i)) :
    (i = 0 ∧ ∃ n : ℤ, w.im = 2 * π * n) ∨
      (i = 1 ∧ ∃ n : ℤ, w.im = h * thinHeight w.re + 2 * π * n) ∨
      (i = 2 ∧ ∃ n : ℤ, w.re = 2 * π * n) := by
  have key : ∀ {x y : ℝ}, Circle.exp x = Circle.exp y → ∃ n : ℤ, x = y + 2 * π * n := fun h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    exact ⟨n, by rw [hn]; ring⟩
  obtain ⟨s, hs⟩ := hw
  fin_cases i
  · obtain ⟨n, hn⟩ := key (x := w.im) (y := 0) (by
      rw [Circle.exp_zero]; exact (congrArg Prod.snd hs).symm)
    exact Or.inl ⟨rfl, n, by rw [hn, zero_add]⟩
  · have h1 : s = Circle.exp w.re := congrArg Prod.fst hs
    have h2 : Circle.exp w.im = Circle.exp (h * thinHeight w.re) := by
      rw [thinHeight_eq]
      refine (congrArg Prod.snd hs).symm.trans ?_
      show Circle.exp (h * profile (s : ℂ).re) = _
      rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Or.inr (Or.inl ⟨rfl, key h2⟩)
  · obtain ⟨n, hn⟩ := key (x := w.re) (y := 0) (by
      rw [Circle.exp_zero]; exact (congrArg Prod.fst hs).symm)
    exact Or.inr (Or.inr ⟨rfl, n, by rw [hn, zero_add]⟩)

/-- **The circles of a thin triple are near the cross.** -/
theorem crossFunction_le_of_mem_thinTriple (hh : |h| ≤ 1 / 50) {i : Fin 3} {w : ℂ}
    (hw : AngleTorus.proj w ∈ range (thinTriple h i)) :
    crossFunction w ≤ (1 - Real.cos (1 / 4)) ^ 2 / 2 := by
  unfold crossFunction
  rcases mem_thinTriple_iff hw with ⟨-, n, hn⟩ | ⟨-, n, hn⟩ | ⟨-, n, hn⟩
  · rw [hn, mul_comm (2 * π), Real.cos_int_mul_two_pi, sub_self, mul_zero]
    positivity
  · have h1 : Real.cos w.im = Real.cos (h * thinHeight w.re) := by
      rw [hn, mul_comm (2 * π), Real.cos_add_int_mul_two_pi]
    have h2 : |h * thinHeight w.re| ≤ 1 / 50 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg h) (abs_thinHeight_le_one _)).trans hh
    have h3 := Real.one_sub_sq_div_two_le_cos (x := h * thinHeight w.re)
    have h4 : (h * thinHeight w.re) ^ 2 ≤ (1 / 50) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h5 := Real.neg_one_le_cos w.re
    have h6 := Real.cos_le_one (h * thinHeight w.re)
    have h7 := (abs_le.1 (Real.cos_bound (x := 1 / 4) (by norm_num [abs_of_pos]))).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h7
    have h8 : 31 / 1000 ≤ 1 - Real.cos (1 / 4) := by linarith
    rw [h1]
    nlinarith
  · rw [hn, mul_comm (2 * π), Real.cos_int_mul_two_pi, sub_self, zero_mul]
    positivity

/-- **The points between the circles.** -/
theorem proj_notMem_thinTriple (h0 : 0 < h) (h1 : h ≤ 1) {w : ℂ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hw : w.im = s * (h * thinHeight w.re)) (hcos : Real.cos w.re ≠ 0)
    (hre : ∀ n : ℤ, w.re ≠ 2 * π * n) (i : Fin 3) :
    AngleTorus.proj w ∉ range (thinTriple h i) := by
  have hπ := Real.pi_gt_three
  have hH : thinHeight w.re ≠ 0 := fun h => hcos (thinHeight_eq_zero_iff.1 h)
  have hle : |h * thinHeight w.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_one₀ h1 (abs_nonneg _) (abs_thinHeight_le_one _)
  have hzero : ∀ {x : ℝ} {n : ℤ}, |x| ≤ 1 → x = 2 * π * n → n = 0 := fun {x n} hx hn => by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hn, abs_mul, abs_of_pos (by positivity)] at hx
    nlinarith
  intro hmem
  rcases mem_thinTriple_iff hmem with ⟨-, n, hn⟩ | ⟨-, n, hn⟩ | ⟨-, n, hn⟩
  · have hab : |w.im| ≤ 1 := by
      rw [hw, abs_mul, abs_of_pos hs.1]
      exact mul_le_one₀ hs.2.le (abs_nonneg _) hle
    rw [hzero hab hn, Int.cast_zero, mul_zero, hw] at hn
    exact mul_ne_zero hs.1.ne' (mul_ne_zero h0.ne' hH) hn
  · have hn' : (s - 1) * (h * thinHeight w.re) = 2 * π * n := by linarith
    have hab : |(s - 1) * (h * thinHeight w.re)| ≤ 1 := by
      rw [abs_mul, abs_of_neg (sub_neg.2 hs.2)]
      exact mul_le_one₀ (by linarith [hs.1]) (abs_nonneg _) hle
    rw [hzero hab hn', Int.cast_zero, mul_zero] at hn'
    exact mul_ne_zero ((sub_neg.2 hs.2).ne) (mul_ne_zero h0.ne' hH) hn'
  · exact hre n hn

/-- A point between the circles is near the lower one. -/
theorem proj_mem_crossNbhd_of_im_eq (h0 : 0 < h) {w : ℂ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hw : w.im = s * (h * thinHeight w.re)) {η : ℝ} (hη : h ≤ η) :
    AngleTorus.proj w ∈ crossNbhd η := by
  refine proj_mem_crossNbhd_iff.2 (Or.inr ⟨0, ?_⟩)
  rw [Int.cast_zero, mul_zero, sub_zero, hw, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hs.1]
  refine lt_of_lt_of_le ?_ hη
  have h1 := mul_le_of_le_one_right h0.le (abs_thinHeight_le_one w.re)
  have h2 : 0 ≤ h * |thinHeight w.re| := by positivity
  nlinarith [hs.1, hs.2]

end FurtherProofs.NeckTriangles

end
