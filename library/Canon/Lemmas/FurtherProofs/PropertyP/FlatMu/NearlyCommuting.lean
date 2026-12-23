/-
Unit quaternions which nearly commute.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square

/-!
# Nearly commuting unit quaternions

Two quaternions which commute with an imaginary one commute.  This is stable.

## Main results

* `FurtherProofs.PropertyP.norm_mul_self_add_one_le`: what nearly anticommutes is nearly
  imaginary.
* `FurtherProofs.PropertyP.norm_mul_sub_mul_le`: what nearly commutes with a nearly imaginary
  quaternion nearly commutes.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

section Quaternions

theorem dist_mul_left_of_norm {a b c : ℍ[ℝ]} (ha : ‖a‖ = 1) : dist (a * b) (a * c) = dist b c := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

theorem dist_mul_right_of_norm {a b c : ℍ[ℝ]} (ha : ‖a‖ = 1) : dist (b * a) (c * a) = dist b c := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, ha, mul_one]

/-- A unit quaternion which nearly anticommutes with another one is nearly a root of `-1`. -/
theorem norm_mul_self_add_one_le {J T : ℍ[ℝ]} (hJ : ‖J‖ = 1) (hT : ‖T‖ = 1) :
    ‖J * J + 1‖ ≤ ‖T * J + J * T‖ := by
  have h1 : J * J + 1 = (2 * J.re) • J := by
    have h2 : J.re ^ 2 + J.imI ^ 2 + J.imJ ^ 2 + J.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hJ, mul_one]
    ext <;> simp <;> linarith
  rw [h1, norm_smul, hJ, mul_one, Real.norm_eq_abs, abs_mul, abs_two, add_comm (T * J)]
  exact two_mul_abs_re_le hT

/-- Two unit quaternions which nearly commute with a nearly imaginary one nearly commute. -/
theorem norm_mul_sub_mul_le {T J U V : ℍ[ℝ]} {ε : ℝ} (hT : ‖T‖ = 1) (hJ : ‖J‖ = 1) (hU : ‖U‖ = 1)
    (hV : ‖V‖ = 1) (hTJ : ‖T * J + J * T‖ ≤ ε) (hTU : ‖T * U - U * T‖ ≤ ε)
    (hTV : ‖T * V - V * T‖ ≤ ε) : ‖U * V - V * U‖ ≤ 4 * ε := by
  rcases le_or_gt (1 / 2) ε with h | h
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hU, hV]
    linarith
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hTJ
  have hre : |T.re| ≤ 1 / 4 := by
    have h1 := two_mul_abs_re_le (x := T) hJ
    linarith
  set X := U * V - V * U with hX
  have hX0 : X.re = 0 := by
    rw [hX]
    simp
    ring
  -- the commutator nearly commutes with `T`
  have h1 : ‖X * T - T * X‖ ≤ 4 * ε := by
    have h2 : X * T - T * X = U * -(T * V - V * T) + (-(T * U - U * T)) * V +
        (V * (T * U - U * T) + (T * V - V * T) * U) := by
      rw [hX]
      noncomm_ring
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_mul, norm_neg, hU, hV, one_mul, mul_one]
    linarith
  have h3 : |(X * T).re| ≤ ε := by
    have h4 : (X * T).re = (U * -(T * V - V * T)).re := by
      rw [hX]
      simp
      ring
    rw [h4]
    refine (abs_re_le_norm _).trans ?_
    rwa [norm_mul, hU, one_mul, norm_neg]
  -- the anticommutator with the imaginary part
  have h5 : X * T + T * X = ((2 * (X * T).re : ℝ) : ℍ[ℝ]) + (2 * T.re) • X := by
    ext <;> simp [hX0] <;> ring
  have h6 : (2 : ℝ) • (X * T) = (X * T - T * X) + (X * T + T * X) := by
    rw [two_smul]
    abel
  have h7 : 2 * ‖X‖ ≤ 4 * ε + (2 * ε + 1 / 2 * ‖X‖) := by
    have h8 : ‖(2 : ℝ) • (X * T)‖ = 2 * ‖X‖ := by
      rw [norm_smul, norm_mul, hT, mul_one, Real.norm_of_nonneg zero_le_two]
    rw [← h8, h6, h5]
    refine (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_mul, abs_two]
      linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

end Quaternions

end FurtherProofs.PropertyP
