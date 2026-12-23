/-
Theta functions whose characteristics differ by integers.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# Characteristics modulo the integers

## Main results

* `FurtherTheory.thetaWithCharacteristic_add_int`: the theta functions are multiples of each other.
* `FurtherTheory.thetaMean_add_int`: the weighted means agree.
-/

noncomputable section

open TopologicalRecursion RiemannSurface
open scoped Real Matrix

namespace FurtherTheory

variable {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ) (m n : Fin g → ℤ)

/-- The terms of the theta functions agree up to a shift and a factor. -/
theorem thetaTerm_add_int (p : Fin g → ℤ) :
    thetaTerm τ (fun i => μ i + m i) (fun i => ν i + n i) w p =
      Complex.exp (2 * π * Complex.I * ∑ i, n i * μ i) * thetaTerm τ μ ν w (p + m) := by
  have h0 : (fun i => (p i : ℂ) + (μ i + m i)) = fun i => (((p + m) i : ℤ) : ℂ) + μ i := by
    funext i
    rw [Pi.add_apply, Int.cast_add]
    ring
  have h1 : ((w + fun i => ν i + n i) ⬝ᵥ fun i => (((p + m) i : ℤ) : ℂ) + μ i) =
      ((w + ν) ⬝ᵥ fun i => (((p + m) i : ℤ) : ℂ) + μ i) + ∑ i, n i * μ i +
        ((∑ i, n i * (p + m) i : ℤ) : ℂ) := by
    simp only [dotProduct, Int.cast_sum, ← Finset.sum_add_distrib, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [thetaTerm, thetaTerm]
  simp only [h0, h1]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨∑ i, n i * (p + m) i, by ring⟩

/-- The theta functions are multiples of each other. -/
theorem thetaWithCharacteristic_add_int :
    thetaWithCharacteristic τ (fun i => μ i + m i) (fun i => ν i + n i) w =
      Complex.exp (2 * π * Complex.I * ∑ i, n i * μ i) * thetaWithCharacteristic τ μ ν w := by
  simp only [thetaWithCharacteristic, thetaTerm_add_int, tsum_mul_left]
  exact congrArg _ ((Equiv.addRight m).tsum_eq (thetaTerm τ μ ν w))

/-- The means that they give agree. -/
theorem thetaMean_add_int (F : (Fin g → ℂ) → PowerSeries ℂ) :
    thetaMean τ (fun i => μ i + m i) (fun i => ν i + n i) w F = thetaMean τ μ ν w F := by
  refine congrArg PowerSeries.evalNegHom (PowerSeries.ext fun χ => ?_)
  have h : ∀ p : Fin g → ℤ, (fun i => (p i : ℂ) + (μ i + m i)) = fun i => ((p + m) i : ℤ) + μ i :=
    fun p => funext fun i => by
      rw [Pi.add_apply, Int.cast_add]
      ring
  simp only [PowerSeries.coeff_mk, thetaWithCharacteristic_add_int, thetaTerm_add_int, h, mul_assoc,
    tsum_mul_left]
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  exact congrArg (· / _) ((Equiv.addRight m).tsum_eq fun p =>
    thetaTerm τ μ ν w p * PowerSeries.coeff χ (F fun i => p i + μ i))

end FurtherTheory

end
