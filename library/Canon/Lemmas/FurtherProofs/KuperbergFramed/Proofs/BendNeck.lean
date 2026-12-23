/-
The neck of a bend in the coordinates at its saddle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BendMorse
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckCore
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendCut

/-!
# The neck of a bend

In the coordinates at the saddle the bent surface is the wall of a neck, and before the neck is
joined the surface is the one whose neck is cut in the middle. The two surfaces differ in a box
around the saddle only.

## Main results

* `bendMorse_symm_spec`: where the box `neckBox` is.
* `neck_eq_height`, `neckCut_eq_bendCut`: the functions in the box.
* `sign_height_eq_sign_bendCut`: the signs of the functions agree off the box.
-/

open Set Metric Real
open Canon.BirthModel (Space height cutoff)

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The cut-off of a bend is `1` near its saddle. -/
theorem cutoff_eq_one_of_norm_le {y : Space} (hy : ‖y‖ ≤ 32) : cutoff y = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg y])

/-- The model of a bend and the one with a cut neck. -/
theorem bendCut_one_apply (y : Space) : bendCut 1 y = height 1 (-1) 0 y +
    cutoff y * (smoothTransition (2 - 12 * y 2 ^ 2) * smoothTransition (2 * y 0 + 2)) :=
  congrFun bendCut_one y

/-- The bent surface is the wall of the neck. -/
theorem neck_eq_height {y : Space} (hy : ‖y‖ ≤ 32) (h0 : -2 ≤ y 0) :
    neck (bendMorse y) = 3 / 2 * height 1 (-1) 0 y := by
  rw [neck_bendMorse h0, height, Canon.BirthModel.coeff, cutoff_eq_one_of_norm_le hy]
  ring

/-- Before the neck is joined the surface is the wall of the neck with a cut. -/
theorem neckCut_eq_bendCut {y : Space} (hy : ‖y‖ ≤ 32) (h0 : -(1 / 2) ≤ y 0) :
    neckCut (bendMorse y) = 3 / 2 * bendCut 1 y := by
  have h1 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := sq_sqrt (by norm_num)
  have h2 : bendMorse y 2 = √(3 / 2) * y 2 := by simp [bendMorse_apply]
  rw [neckCut, neck_eq_height hy (by linarith), bendCut_one_apply, cutoff_eq_one_of_norm_le hy, h2,
    mul_pow, h1, smoothTransition.one_of_one_le (show 1 ≤ 2 * y 0 + 2 by linarith)]
  ring_nf

/-- The place of the box. -/
theorem bendMorse_symm_spec {q : Space} (hq : q ∈ neckBox) :
    q ∈ bendMorse.target ∧ -(1 / 2) < bendMorse.symm q 0 ∧ ‖bendMorse.symm q‖ ≤ 4 := by
  obtain ⟨h1, h2⟩ := hq
  have hqt : q ∈ bendMorse.target := by
    rw [bendMorse_target]
    change -√2 < q 0
    have h3 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
    nlinarith [sqrt_nonneg 2, sq_nonneg (q 1)]
  have hy := bendMorse.map_target hqt
  have hq := bendMorse.right_inv hqt
  rw [bendMorse_source] at hy
  set y := bendMorse.symm q
  have hy0 : -1 < y 0 := hy
  rw [bendMorse_apply] at hq
  have e0 : bendLine (y 0) = q 0 := by rw [← hq]; simp
  have e1 : √(3 / 2) * y 1 = q 1 := by rw [← hq]; simp
  have e2 : √(3 / 2) * y 2 = q 2 := by rw [← hq]; simp
  have h32 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := sq_sqrt (by norm_num)
  have hlow : -(1 / 2) < y 0 := by
    by_contra! h
    have h3 := strictMonoOn_bendLine.monotoneOn hy0.le (show -1 ≤ -(1 / 2 : ℝ) by norm_num) h
    rw [e0, bendLine] at h3
    have h4 : √((-(1 / 2) + 2) / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [sq_sqrt (by norm_num)]
      norm_num
    nlinarith [sqrt_nonneg ((-(1 / 2) + 2) / 2), sq_nonneg (q 1)]
  have hup : y 0 ≤ 3 := by
    by_contra! h
    have h3 := strictMonoOn_bendLine.monotoneOn (show -1 ≤ (3 : ℝ) by norm_num) hy0.le h.le
    rw [e0, bendLine] at h3
    have h4 : √((3 + 2) / 2) ^ 2 = (5 / 2 : ℝ) := by
      rw [sq_sqrt (by norm_num)]
      norm_num
    nlinarith [sqrt_nonneg ((3 + 2) / 2), sq_nonneg (q 1)]
  refine ⟨hqt, hlow, abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2⟩
  have hN : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h5 : 3 / 2 * y 1 ^ 2 = q 1 ^ 2 := by rw [← e1, mul_pow, h32]
  have h6 : 3 / 2 * y 2 ^ 2 = q 2 ^ 2 := by rw [← e2, mul_pow, h32]
  have h7 : q 2 ^ 2 ≤ 9 / 16 := by nlinarith [sq_abs (q 2), abs_nonneg (q 2)]
  rw [hN]
  nlinarith [sq_nonneg (q 0)]

/-- **The signs of the functions agree off the box.** -/
theorem sign_height_eq_sign_bendCut {y : Space} (hy : y ∉ bendMorse.symm '' neckBox) :
    SignType.sign (height 1 (-1) 0 y) = SignType.sign (bendCut 1 y) := by
  have hI (x : ℝ) : 0 ≤ smoothTransition x ∧ smoothTransition x ≤ 1 :=
    ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
  have hc : 0 ≤ cutoff y ∧ cutoff y ≤ 1 := hI _
  rw [bendCut_one_apply]
  have hpos : 0 ≤ cutoff y *
      (smoothTransition (2 - 12 * y 2 ^ 2) * smoothTransition (2 * y 0 + 2)) :=
    mul_nonneg hc.1 (mul_nonneg (hI _).1 (hI _).1)
  by_cases h1 : 2 - 12 * y 2 ^ 2 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h1, zero_mul, mul_zero, add_zero]
  by_cases h2 : 2 * y 0 + 2 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h2, mul_zero, mul_zero, add_zero]
  push Not at h1 h2
  have hh : 0 < height 1 (-1) 0 y := by
    by_contra! hh
    rcases le_or_gt ‖y‖ 32 with h3 | h3
    · refine hy ⟨bendMorse y, ?_, bendMorse.left_inv ?_⟩
      · have h4 := neck_eq_height h3 (by linarith)
        have h5 : bendMorse y 2 = √(3 / 2) * y 2 := by simp [bendMorse_apply]
        have h6 : bendMorse y 2 ^ 2 = 3 / 2 * y 2 ^ 2 := by
          rw [h5, mul_pow, sq_sqrt (by norm_num)]
        rw [neck] at h4
        exact ⟨by linarith, abs_le_of_sq_le_sq (by linarith) (by norm_num)⟩
      · rw [bendMorse_source]
        change -1 < y 0
        linarith
    · have hN : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rw [height, Canon.BirthModel.coeff] at hh
      have h4 : 1024 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        rw [← hN]
        nlinarith
      generalize y 0 = x at *
      generalize y 1 = v at *
      generalize y 2 = w at *
      generalize cutoff y = c at *
      have h5 : -|x| ≤ (1 - 2 * c) * x := by
        rcases abs_cases x with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6] <;> nlinarith
      rcases le_or_gt 2 x with h6 | h6
      · rw [abs_of_nonneg (by linarith)] at h5
        nlinarith [sq_nonneg v, mul_nonneg (sub_nonneg.2 h6) (sq_nonneg x)]
      · have h7 : |x| ≤ 2 := abs_le.2 ⟨by linarith, h6.le⟩
        have h8 : x ^ 2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
        have h9 : -8 ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x + 2 by linarith)]
        nlinarith
  rw [sign_pos hh, sign_pos (by linarith)]

end FurtherProofs.KuperbergFramed

end
