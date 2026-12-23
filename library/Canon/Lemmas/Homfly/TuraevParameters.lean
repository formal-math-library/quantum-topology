/-
The parameters of Turaev's quantisation as functions of `h`.
-/
import Canon.Homfly.TuraevParameters
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The parameters of Turaev's quantisation

The twist is the power series of the function `v = e^(Nh/2)`, and the circle value is the one power
series `δ` with `h δ = v - v⁻¹`.

## Main results

* `Homfly.hasSum_turaevTwist`: the sum of the series of the twist.
* `Homfly.eq_turaevCircleValue_iff`: the equation of the circle value.
-/

open PowerSeries

namespace Homfly

/-- The twist of Turaev's quantisation is the power series of `h ↦ e^(Nh/2)`: it converges for all
complex `h`, with this sum. -/
theorem hasSum_turaevTwist (N : ℕ) (h : ℂ) :
    HasSum (fun m => ((coeff m (turaevTwist N) : ℚ) : ℂ) * h ^ m) (Complex.exp (N * h / 2)) := by
  have key := NormedSpace.expSeries_div_hasSum_exp (N * h / 2 : ℂ)
  rw [← Complex.exp_eq_exp_ℂ] at key
  have hm (m : ℕ) :
      ((coeff m (turaevTwist N) : ℚ) : ℂ) * h ^ m = (N * h / 2) ^ m / m.factorial := by
    rw [turaevTwist, coeff_rescale, coeff_exp]
    simp [div_pow, mul_pow]
    ring
  simpa only [hm] using key

/-- The circle value `δ` of Turaev's quantisation is the one power series with `h δ = v - v⁻¹`,
where `v` is the twist. -/
theorem eq_turaevCircleValue_iff (N : ℕ) (δ : PowerSeries ℚ) :
    δ = turaevCircleValue N ↔ X * δ = turaevTwist N - (turaevTwist N)⁻¹ := by
  have h0 : constantCoeff (turaevTwist N) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, turaevTwist, coeff_rescale, coeff_exp]
    norm_num
  have hinv : (turaevTwist N)⁻¹ = rescale (-((N : ℚ) / 2)) (exp ℚ) := by
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one h0, mul_comm, turaevTwist,
      exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp
  have key : X * turaevCircleValue N = turaevTwist N - (turaevTwist N)⁻¹ := by
    ext (_ | m)
    · rw [hinv, map_sub, coeff_zero_X_mul, turaevTwist, coeff_rescale, coeff_rescale]
      simp
    · rw [coeff_succ_X_mul, hinv, turaevCircleValue, coeff_mk]
  exact ⟨fun h => h ▸ key, fun h => mul_left_cancel₀ X_ne_zero (h.trans key.symm)⟩

end Homfly
