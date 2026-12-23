/-
Two translations with anticommuting twists: functions without parallel sections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy.Core
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Quaternion
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Quaternions which nearly anticommute

* `FurtherProofs.PropertyP.commute_projection`: the parts of two quaternions which commute with an
  imaginary quaternion commute.
* `FurtherProofs.PropertyP.norm_le_of_norm_anticommutator_le`: no imaginary quaternion nearly
  commutes with two unit quaternions which nearly anticommute.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] starModule_quaternion

/-- The parts of two quaternions which commute with an imaginary quaternion commute. -/
theorem commute_projection {v : ℍ[ℝ]} (hv : v.re = 0) (c d : ℍ[ℝ]) :
    (‖v‖ ^ 2 • c - v * c * v) * (‖v‖ ^ 2 • d - v * d * v) =
      (‖v‖ ^ 2 • d - v * d * v) * (‖v‖ ^ 2 • c - v * c * v) := by
  have hn : ‖v‖ ^ 2 = v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hv]
    ring
  rw [hn]
  ext <;> simp [hv] <;> ring

/-- **No imaginary quaternion nearly commutes with two unit quaternions which nearly
anticommute.** -/
theorem norm_le_of_norm_anticommutator_le {v c d : ℍ[ℝ]} (hv : v.re = 0) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (h : ‖c * d + d * c‖ ≤ 1) : ‖v‖ ≤ ‖v * c - c * v‖ + ‖v * d - d * v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  set n := ‖v‖
  have hn : 0 < n := norm_pos_iff.2 hv0
  have hvv : v * v = -((n ^ 2 : ℝ) • (1 : ℍ[ℝ])) := by
    have h1 : star v = -v := Quaternion.star_eq_neg.2 hv
    have h2 := Quaternion.self_mul_star v
    rw [h1, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h2
    rw [← neg_eq_iff_eq_neg, h2, pow_two]
    ext <;> simp [n]
  set w := v * c - c * v with hw
  set z := v * d - d * v with hz
  set P := n ^ 2 • c - v * c * v with hP
  have hPn : ‖P‖ ≤ 2 * n ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_mul, norm_mul, hc, norm_pow, Real.norm_of_nonneg hn.le]
    ring
  have e1 : P = (2 * n ^ 2) • c + v * w := by
    rw [hP, hw, mul_sub, ← mul_assoc, hvv, ← mul_assoc]
    simp
    module
  have e2 : n ^ 2 • d - v * d * v = (2 * n ^ 2) • d + v * z := by
    rw [hz, mul_sub, ← mul_assoc, hvv, ← mul_assoc]
    simp
    module
  have e3 := commute_projection hv c d
  rw [e2] at e3
  have e4 : (4 * n ^ 4) • (c * d - d * c) =
      (2 * n ^ 2) • (d * (v * w) - v * w * d) + (v * z * P - P * (v * z)) := by
    have e5 : (2 * n ^ 2) • (P * d - d * P) = v * z * P - P * (v * z) := by
      have : P * ((2 * n ^ 2) • d + v * z) = ((2 * n ^ 2) • d + v * z) * P := e3
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at this
      rw [smul_sub]
      linear_combination (norm := module) this
    rw [← e5, e1]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have e6 : 4 * n ^ 4 * ‖c * d - d * c‖ ≤ 4 * n ^ 3 * (‖w‖ + ‖z‖) := by
    have h1 : ‖d * (v * w) - v * w * d‖ ≤ 2 * (n * ‖w‖) := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [norm_mul, hd]
      ring
    have h2 : ‖v * z * P - P * (v * z)‖ ≤ 2 * (n * ‖z‖) * (2 * n ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left hPn (mul_nonneg hn.le (norm_nonneg z))]
    have h3 := congrArg norm e4
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h4 : 2 * n ^ 2 * ‖d * (v * w) - v * w * d‖ ≤ 2 * n ^ 2 * (2 * (n * ‖w‖)) := by gcongr
    linarith
  have e7 : 1 ≤ ‖c * d - d * c‖ := by
    have h1 : (2 : ℝ) • (c * d) = (c * d + d * c) + (c * d - d * c) := by module
    have h2 := congrArg norm h1
    rw [norm_smul, norm_mul, hc, hd, Real.norm_ofNat] at h2
    linarith [norm_add_le (c * d + d * c) (c * d - d * c)]
  have h5 : 0 < 4 * n ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ h5
  calc 4 * n ^ 3 * n = 4 * n ^ 4 * 1 := by ring
    _ ≤ 4 * n ^ 4 * ‖c * d - d * c‖ := by gcongr
    _ ≤ _ := e6

end FurtherProofs.PropertyP
