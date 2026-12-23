import Canon.Lemmas.StateIntegral.Kernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LevelDilog

/-!
# Faddeev's quantum dilogarithm

The proofs use the integral `VolumeConjecture.Expansion.levelDilog L` of a real level `L ≥ 1`, and
`Canon.QuantumDilog.qdilog N` of a natural level `N`. After a linear change of the variable it is a
logarithm of the official function `Complex.faddeevPhi b` at `b = √L`, on the strip on which the
official function is given by an integral.

## Main results

* `faddeevPhi_sqrt_eq_exp_levelDilog`: real levels.
* `faddeevPhi_sqrt_eq_exp_qdilog`: natural levels.
-/

open Complex MeasureTheory Canon.QuantumDilog VolumeConjecture.Expansion

namespace Published3.Links.FaddeevDilogarithm

/-- The official quantum dilogarithm with `b = √L` is the exponential of the integral of level
`L`. -/
theorem faddeevPhi_sqrt_eq_exp_levelDilog {L : ℝ} (hL : 1 ≤ L) {u : ℂ}
    (hu : |u.re - 1 / 2| < (1 + L⁻¹) / 2) :
    faddeevPhi √L (I * √L * (u - 1 / 2)) = exp (levelDilog L u) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hb : 0 < √L := Real.sqrt_pos.2 hL0
  have hb1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have hbL : (√L : ℂ) * √L = L := by rw [← ofReal_mul, Real.mul_self_sqrt hL0.le]
  have hb' : (√L : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have him : (I * √L * (u - 1 / 2)).im = √L * (u.re - 1 / 2) := by
    simp
  have hz : |(I * √L * (u - 1 / 2)).im| < (√L + (√L)⁻¹) / 2 := by
    rw [him, abs_mul, abs_of_pos hb]
    calc √L * |u.re - 1 / 2| < √L * ((1 + L⁻¹) / 2) := mul_lt_mul_of_pos_left hu hb
      _ = (√L + (√L)⁻¹) / 2 := by
        have h : √L * L⁻¹ = (√L)⁻¹ := by
          rw [← div_eq_mul_inv, div_eq_iff hL0.ne', ← Real.mul_self_sqrt hL0.le]
          simp [hb.ne']
        rw [← h]
        ring
  rw [StateIntegral.faddeevPhi_eq hb hz, min_eq_right ((inv_le_one_of_one_le₀ hb1).trans hb1),
    levelDilog, sechIntegral]
  congr 1
  have h := Measure.integral_comp_mul_left
    (fun s : ℝ => exp ((2 * u - 1) * contour s) * levelWeight L s) √L
  rw [abs_of_pos (inv_pos.2 hb), eq_comm, inv_smul_eq_iff₀ hb.ne', ← integral_smul] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hc : contour (√L * t) = √L * (t + (Real.pi * (√L)⁻¹ / 2 : ℝ) * I) := by
    rw [contour]
    push_cast
    field_simp
  simp only [StateIntegral.phiKernel, levelWeight, hc, real_smul]
  generalize (t : ℂ) + (Real.pi * (√L)⁻¹ / 2 : ℝ) * I = w
  rw [← hbL, mul_div_mul_left _ _ hb', show -2 * I * (I * √L * (u - 1 / 2)) * w =
    (2 * u - 1) * (√L * w) by linear_combination (-2 * √L * (u - 1 / 2) * w) * I_mul_I]
  field_simp

/-- The official quantum dilogarithm with `b = √N` is the exponential of the integral of the natural
level `N`. -/
theorem faddeevPhi_sqrt_eq_exp_qdilog {N : ℕ} (hN : 0 < N) {u : ℂ}
    (hu : |u.re - 1 / 2| < (1 + (N : ℝ)⁻¹) / 2) :
    faddeevPhi √N (I * √N * (u - 1 / 2)) = exp (qdilog N u) := by
  rw [faddeevPhi_sqrt_eq_exp_levelDilog (Nat.one_le_cast.2 hN) hu, levelDilog_natCast]

end Published3.Links.FaddeevDilogarithm
