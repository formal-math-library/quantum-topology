/-
Points of the circle near minus one by the tangent of half their angle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CutMap

/-!
# The half angle

The points of the unit circle other than `1` are `-(1 + ip) / (1 - ip)` for one real `p`, the
tangent of half the angle from `-1`.

## Main definitions and results

* `FurtherProofs.PropertyP.ofHalfAngle`, `FurtherProofs.PropertyP.halfAngle`
* `FurtherProofs.PropertyP.ofHalfAngle_halfAngle`
-/

noncomputable section

open Complex
open scoped ContDiff

namespace FurtherProofs.PropertyP

/-- The point `-(1 + ip) / (1 - ip)` of the unit circle. -/
def ofHalfAngle (p : ℝ) : ℂ := ⟨(p ^ 2 - 1) / (1 + p ^ 2), -(2 * p) / (1 + p ^ 2)⟩

/-- The tangent of half the angle from `-1` of a point of the unit circle. -/
def halfAngle (z : ℂ) : ℝ := -z.im / (1 - z.re)

variable {p : ℝ} {z : ℂ}

private theorem one_add_sq_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

/-- The point is on the unit circle. -/
theorem norm_ofHalfAngle (p : ℝ) : ‖ofHalfAngle p‖ = 1 := by
  have h := (one_add_sq_pos p).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
  simp only [ofHalfAngle]
  field_simp
  ring

/-- The point is the value of `cutMap` at `-1`. -/
theorem cutMap_neg_one (p c : ℝ) : cutMap p c (-1) = ofHalfAngle p := by
  have h := (one_add_sq_pos p).ne'
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have h1 : normSq (cutRoot p c (-1)) = 4 * (1 + p ^ 2) := by
    rw [normSq_cutRoot hn]
    norm_num [normSq_apply]
    ring
  refine Complex.ext ?_ ?_
  · rw [re_cutMap hn, h1]
    norm_num [normSq_apply, ofHalfAngle]
    field_simp
    ring
  · rw [im_cutMap hn, h1]
    norm_num [normSq_apply, ofHalfAngle]
    field_simp

/-- Near `-1` the tangent is less than one. -/
theorem re_ofHalfAngle_neg (h : |p| < 1) : (ofHalfAngle p).re < 0 :=
  div_neg_of_neg_of_pos (by linarith [(sq_lt_one_iff_abs_lt_one p).2 h]) (one_add_sq_pos p)

/-- The angle is smooth in its tangent. -/
theorem contDiff_ofHalfAngle : ContDiff ℝ ∞ ofHalfAngle := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ => (p ^ 2 - 1) / (1 + p ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ => p ^ 2 - 1).div (by fun_prop)
      fun p => (one_add_sq_pos p).ne'
  have h2 : ContDiff ℝ ∞ fun p : ℝ => -(2 * p) / (1 + p ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ => -(2 * p)).div (by fun_prop)
      fun p => (one_add_sq_pos p).ne'
  exact equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)

/-- On the unit circle only `1` has the real part one. -/
theorem re_lt_one (hz : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 1 := by
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  refine ((re_le_norm z).trans_eq hz).lt_of_ne fun h => h1 (Complex.ext h ?_)
  simpa [h] using h2

/-- A point of the circle is given by the tangent of half its angle. -/
theorem ofHalfAngle_halfAngle (hz : ‖z‖ = 1) (h1 : z ≠ 1) : ofHalfAngle (halfAngle z) = z := by
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have h3 : 1 - z.re ≠ 0 := (sub_pos.2 (re_lt_one hz h1)).ne'
  have h4 : 1 + halfAngle z ^ 2 = 2 / (1 - z.re) := by
    rw [halfAngle]
    field_simp
    linear_combination h2
  refine Complex.ext ?_ ?_
  · show (halfAngle z ^ 2 - 1) / (1 + halfAngle z ^ 2) = z.re
    rw [show halfAngle z ^ 2 - 1 = 1 + halfAngle z ^ 2 - 2 by ring, h4]
    field_simp
    ring
  · show -(2 * halfAngle z) / (1 + halfAngle z ^ 2) = z.im
    rw [h4, halfAngle]
    field_simp

/-- The tangent of the half angle of a point. -/
theorem halfAngle_ofHalfAngle (p : ℝ) : halfAngle (ofHalfAngle p) = p := by
  have h := (one_add_sq_pos p).ne'
  have h1 : 1 - (p ^ 2 - 1) / (1 + p ^ 2) = 2 / (1 + p ^ 2) := by
    field_simp
    ring
  simp only [halfAngle, ofHalfAngle, h1]
  field_simp

/-- The tangent is zero at `-1` only. -/
theorem halfAngle_eq_zero_iff (hz : ‖z‖ = 1) (h1 : z ≠ 1) : halfAngle z = 0 ↔ z = -1 := by
  refine ⟨fun h => ?_, fun h => by simp [h, halfAngle]⟩
  rw [← ofHalfAngle_halfAngle hz h1, h]
  exact Complex.ext (by simp [ofHalfAngle]) (by simp [ofHalfAngle])

/-- On the left half of the circle only `-1` is real. -/
theorem eq_neg_one_iff (hz : ‖z‖ = 1) (h : z.re < 0) : z = -1 ↔ z.im = 0 := by
  rw [← halfAngle_eq_zero_iff hz fun h1 => by norm_num [h1] at h, halfAngle, div_eq_zero_iff,
    neg_eq_zero, or_iff_left (by linarith)]

/-- The tangent is smooth off `1`. -/
theorem contDiffAt_halfAngle (h : z.re ≠ 1) : ContDiffAt ℝ ∞ halfAngle z :=
  (imCLM.contDiff.neg.contDiffAt).div (contDiffAt_const.sub reCLM.contDiff.contDiffAt)
    (sub_ne_zero.2 h.symm)

/-- The tangent is less than one exactly at the points with negative real part. -/
theorem abs_halfAngle_lt_one (hz : ‖z‖ = 1) (h : z.re < 0) : |halfAngle z| < 1 := by
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  rw [← sq_lt_one_iff_abs_lt_one, halfAngle, div_pow, div_lt_one (by nlinarith)]
  nlinarith

end FurtherProofs.PropertyP
