/-
Means with the weights of a theta function of one variable.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.ThetaLowGenus

/-!
# Theta means in genus one

In genus one the mean of the lattice points is the logarithmic derivative of Jacobi's theta
function.

## Main results

* `FurtherTheory.coeff_one_thetaMean`: the mean of the lattice points.
-/

noncomputable section

open TopologicalRecursion RiemannSurface
open scoped Real

namespace FurtherTheory

variable (τ w : ℂ)

/-- The mean of the lattice points is the logarithmic derivative of the theta function. -/
theorem coeff_one_thetaMean : PowerSeries.coeff 1 (thetaMean !![τ] 0 0 (fun _ => w) fun p =>
      1 - PowerSeries.C (p 0) * PowerSeries.X) =
    (2 * π * Complex.I)⁻¹ * (jacobiTheta₂' w τ / jacobiTheta₂ w τ) := by
  have h : ∀ p : Fin 1 → ℤ, jacobiTheta₂_term (p 0) w τ * PowerSeries.coeff 1
      (1 - PowerSeries.C ((p 0 : ℂ) + (0 : Fin 1 → ℂ) 0) * PowerSeries.X) =
        -(2 * π * Complex.I)⁻¹ * jacobiTheta₂'_term (p 0) w τ := fun p => by
    have h0 : 2 * π * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
    rw [jacobiTheta₂'_term, neg_mul, ← mul_assoc, inv_mul_cancel_left₀ h0]
    simp [PowerSeries.coeff_one, mul_comm]
  rw [thetaMean, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    thetaWithCharacteristic_fin_one]
  simp only [thetaTerm_fin_one, h]
  rw [tsum_mul_left, mul_div_assoc, pow_one, neg_mul, neg_mul, one_mul, neg_neg]
  exact congrArg (fun c => _ * (c / _)) ((Equiv.funUnique (Fin 1) ℤ).tsum_eq fun n =>
    jacobiTheta₂'_term n w τ)

end FurtherTheory

end
