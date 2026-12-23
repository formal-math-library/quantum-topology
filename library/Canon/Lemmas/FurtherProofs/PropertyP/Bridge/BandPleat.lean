/-
The last pleated surface over a band next to the saddle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SaddleHandle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The last pleated surface over a band

Over the annulus `saddleBand` the zeros of `flatPleat` are the annulus at height zero, but for a small
disc around the saddle.

## Main results

* `FurtherProofs.PropertyP.flatPleat_eq`
* `FurtherProofs.PropertyP.mul_flatPleat_saddleBand_pos`
-/

open Real

noncomputable section

namespace FurtherProofs.PropertyP

variable {c : ℂ → ℝ} {q : ℂ × ℝ}

/-- The last function off neighbourhoods of the hole and of the marked points. -/
theorem flatPleat_eq (h1 : saddleDist q.1 ≤ 29 / 20) (h2 : 1 / 750 ≤ 1 - saddleLevel q.1 ^ 2) :
    flatPleat c q = lowFold q.1 q.2 +
      (1 - smoothTransition (332 * saddleDist q.1 + 316 * saddleLevel q.1 - 2)) *
        mixedLevel c q.1 := by
  have h3 : rimBump 31 3000 1 q.1 = 1 := by
    rw [rimBump, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul]
  have h4 : rimBump 30 1500 1 q.1 = 1 := by
    rw [rimBump, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul]
  rw [flatPleat, lowPleat, levelPleat, h3, h4]
  ring

/-- The angle of the point of the band. -/
private def bandAngle (w : ℂ) : ℝ := π * (smoothTransition (-2 * cos w.im) / 4 + w.re / 20)

private theorem saddleLevel_saddleBand (w : ℂ) :
    saddleLevel (saddleBand w) = (cos w.im - cos (bandAngle w)) / 2 := by
  have h1 : 2 * π * (saddleBand w).re = π + bandAngle w := by
    simp only [saddleBand, bandAngle]
    ring
  have h2 : 2 * π * (saddleBand w).im = π + w.im := by
    simp only [saddleBand]
    field_simp
  rw [saddleLevel, h1, h2, add_comm π, add_comm π, cos_add_pi, cos_add_pi]
  ring

private theorem saddleDist_saddleBand (w : ℂ) :
    saddleDist (saddleBand w) = (2 - cos w.im - cos (bandAngle w)) / 2 := by
  have h1 : 2 * π * (saddleBand w).re = π + bandAngle w := by
    simp only [saddleBand, bandAngle]
    ring
  have h2 : 2 * π * (saddleBand w).im = π + w.im := by
    simp only [saddleBand]
    field_simp
  rw [saddleDist, h1, h2, add_comm π, add_comm π, cos_add_pi, cos_add_pi]
  ring

private theorem abs_bandAngle_le {w : ℂ} (hw : |w.re| < 4) : |bandAngle w| ≤ π * (9 / 20) := by
  have h1 := smoothTransition.nonneg (-2 * cos w.im)
  have h2 := smoothTransition.le_one (-2 * cos w.im)
  obtain ⟨h3, h4⟩ := abs_lt.1 hw
  rw [bandAngle, abs_mul, abs_of_pos pi_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) pi_pos.le

private theorem cos_bandAngle_ge {w : ℂ} (hw : |w.re| < 4) : 1 / 10 ≤ cos (bandAngle w) := by
  have h1 := abs_bandAngle_le hw
  have h2 := one_sub_mul_le_cos (abs_nonneg (bandAngle w)) (by linarith [pi_pos])
  have h3 : 2 / π * |bandAngle w| ≤ 2 / π * (π * (9 / 20)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 2 / π * (π * (9 / 20)) = 9 / 10 := by
    field_simp
    norm_num
  rw [cos_abs] at h2
  linarith

/-- On the band the distance from the saddle is bounded. -/
theorem saddleDist_saddleBand_le {w : ℂ} (hw : |w.re| < 4) : saddleDist (saddleBand w) ≤ 29 / 20 := by
  rw [saddleDist_saddleBand]
  linarith [cos_bandAngle_ge hw, neg_one_le_cos w.im]

/-- The band avoids neighbourhoods of the marked points. -/
theorem saddleLevel_saddleBand_sq_le {w : ℂ} (hw : |w.re| < 4) :
    1 / 750 ≤ 1 - saddleLevel (saddleBand w) ^ 2 := by
  have h1 := cos_bandAngle_ge hw
  have h2 := cos_le_one w.im
  have h3 := neg_one_le_cos w.im
  rw [saddleLevel_saddleBand]
  rcases le_or_gt (-1 / 2) (cos w.im) with h4 | h4
  · have h5 := cos_le_one (bandAngle w)
    nlinarith
  · have h5 : smoothTransition (-2 * cos w.im) = 1 := smoothTransition.one_of_one_le (by linarith)
    have h6 : π * (1 / 20) ≤ bandAngle w := by
      rw [bandAngle, h5]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hw).1]) pi_pos.le
    have h7 := cos_le_one_sub_mul_cos_sq (x := bandAngle w)
      ((abs_bandAngle_le hw).trans (by linarith [pi_pos]))
    have h8 : (π * (1 / 20)) ^ 2 ≤ bandAngle w ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    have h9 : 2 / π ^ 2 * (π * (1 / 20)) ^ 2 ≤ 2 / π ^ 2 * bandAngle w ^ 2 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h10 : 2 / π ^ 2 * (π * (1 / 20)) ^ 2 = 1 / 200 := by
      field_simp
      norm_num
    have h11 : cos (bandAngle w) ≤ 199 / 200 := by linarith
    nlinarith

/-- Off a disc around the saddle the surface over the band is flat. -/
theorem three_le_of_saddleBand {w : ℂ} (hw : |w.re| < 4) (hw' : |w.im| ≤ π)
    (h : 1 ≤ |w.re| ∨ 1 ≤ |w.im|) :
    3 ≤ 332 * saddleDist (saddleBand w) + 316 * saddleLevel (saddleBand w) := by
  have h1 := cos_le_one (bandAngle w)
  have h2 := cos_le_one w.im
  rw [saddleLevel_saddleBand, saddleDist_saddleBand]
  rcases le_or_gt 1 |w.im| with h3 | h3
  · have h4 : cos w.im ≤ cos 1 := by
      rw [← cos_abs w.im]
      exact cos_le_cos_of_nonneg_of_le_pi zero_le_one hw' h3
    linarith [cos_one_le]
  · have h4 := h.resolve_right h3.not_ge
    have h5 : 0 < cos w.im := cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.1 h3).1, pi_gt_three], by linarith [(abs_lt.1 h3).2, pi_gt_three]⟩
    have h6 : smoothTransition (-2 * cos w.im) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    have h7 : bandAngle w = π / 20 * w.re := by
      rw [bandAngle, h6]
      ring
    have h8 : |bandAngle w| = π / 20 * |w.re| := by
      rw [h7, abs_mul, abs_of_pos (by positivity)]
    have h9 : |bandAngle w| ≤ 1 := by
      rw [h8]
      nlinarith [pi_lt_four]
    have h10 := (abs_le.1 (cos_bound h9)).2
    have h11 : 3 / 20 ≤ |bandAngle w| := by
      rw [h8]
      nlinarith [pi_gt_three]
    have h12 : bandAngle w ^ 2 = |bandAngle w| ^ 2 := (sq_abs _).symm
    have h13 : |bandAngle w| ^ 4 ≤ |bandAngle w| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) h9
      (by norm_num)
    nlinarith

theorem abs_saddleLevel_le_saddleDist (z : ℂ) : |saddleLevel z| ≤ saddleDist z := by
  have h1 := neg_one_le_cos (2 * π * z.re)
  have h2 := neg_one_le_cos (2 * π * z.im)
  have h3 := cos_le_one (2 * π * z.re)
  have h4 := cos_le_one (2 * π * z.im)
  rw [saddleLevel, saddleDist]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem le_lowFold_factor (z : ℂ) :
    min (saddleDist z) 1 ≤ saddleDist z +
      smoothTransition (4 * saddleDist z - 2) * (1 - saddleDist z) := by
  have h1 := smoothTransition.nonneg (4 * saddleDist z - 2)
  have h2 := smoothTransition.le_one (4 * saddleDist z - 2)
  rcases le_total (saddleDist z) 1 with h3 | h3
  · rw [min_eq_left h3]
    nlinarith
  · rw [min_eq_right h3]
    nlinarith

/-- **The last surface over the band** is flat off a small box: `flatPleat` has the sign of the
height. -/
theorem mul_flatPleat_saddleBand_pos {w : ℂ} {t : ℝ} (hw : |w.re| < 4) (hw' : |w.im| ≤ π)
    (h : 1 ≤ |w.re| ∨ 1 ≤ |w.im| ∨ 1 / 2 ≤ |t|) :
    t = 0 ∧ flatPleat c (saddleBand w, 3 / 2 * t) = 0 ∨
      0 < t * flatPleat c (saddleBand w, 3 / 2 * t) := by
  set z := saddleBand w
  have h1 := saddleDist_saddleBand_le hw
  have h2 := saddleLevel_saddleBand_sq_le hw
  have h3 := abs_saddleLevel_le_saddleDist z
  have h4 := flatPleat_eq (c := c) (q := (z, 3 / 2 * t)) h1 h2
  set κ := saddleDist z + smoothTransition (4 * saddleDist z - 2) * (1 - saddleDist z)
  have h5 : min (saddleDist z) 1 ≤ κ := le_lowFold_factor z
  have h6 : lowFold z (3 / 2 * t) = 5 * t * ((25 * t ^ 2 - 1) / 1600 + κ) := by
    simp only [lowFold, κ]
    ring
  by_cases h7 : 3 ≤ 332 * saddleDist z + 316 * saddleLevel z
  · simp only [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 332 * saddleDist z +
      316 * saddleLevel z - 2 by linarith), sub_self, zero_mul, add_zero, h6] at h4
    have h8 : 1 / 1600 < κ := by
      refine lt_of_lt_of_le (lt_min ?_ (by norm_num)) h5
      linarith [(abs_le.1 h3).2]
    rcases eq_or_ne t 0 with rfl | h9
    · exact .inl ⟨rfl, by rw [h4]; ring⟩
    · right
      have h10 : 0 < t ^ 2 := by positivity
      have h11 : 0 < (25 * t ^ 2 - 1) / 1600 + κ := by linarith
      rw [h4]
      have := mul_pos h10 h11
      nlinarith
  · have h8 : |w.re| < 1 := lt_of_not_ge fun h8 => h7 (three_le_of_saddleBand hw hw' (.inl h8))
    have h9 : |w.im| < 1 := lt_of_not_ge fun h9 => h7 (three_le_of_saddleBand hw hw' (.inr h9))
    have h10 : 1 / 2 ≤ |t| := (h.resolve_left h8.not_ge).resolve_left h9.not_ge
    have h11 : 0 < cos w.im := cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.1 h9).1, pi_gt_three], by linarith [(abs_lt.1 h9).2, pi_gt_three]⟩
    have h12 : z = saddlePoint w := by
      simp only [z, saddleBand, smoothTransition.zero_of_nonpos (by linarith : -2 * cos w.im ≤ 0),
        saddlePoint, zero_div, add_zero]
    have h13 := mul_flatPleat_pos (c := c) (w := w) (t := t) (by linarith) (by linarith)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith)
    rw [← h12] at h13
    exact .inr (by linarith)

end FurtherProofs.PropertyP
