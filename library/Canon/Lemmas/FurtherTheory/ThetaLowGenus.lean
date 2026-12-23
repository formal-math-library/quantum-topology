/-
Theta functions with characteristics in genus zero and one.
-/
import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Theta functions in genus zero and one

In genus zero the theta function is `1`, in genus one that without characteristics is Jacobi's.

## Main results

* `FurtherTheory.thetaWithCharacteristic_of_genus_zero`,
  `FurtherTheory.thetaWithCharacteristic_fin_one`: the theta functions.
* `FurtherTheory.jacobiTheta₂_I_ne_zero`, `FurtherTheory.jacobiTheta₂'_half`: the theta function and
  its derivative at half a period.
-/

noncomputable section

open RiemannSurface
open scoped Real

namespace FurtherTheory

/-- The theta function of the empty matrix is `1`. -/
theorem thetaWithCharacteristic_of_genus_zero (τ : Matrix (Fin 0) (Fin 0) ℂ) (μ ν w : Fin 0 → ℂ) :
    RiemannSurface.thetaWithCharacteristic τ μ ν w = 1 := by
  rw [RiemannSurface.thetaWithCharacteristic, tsum_fintype, Fintype.sum_unique]
  simp [RiemannSurface.thetaTerm]

variable (τ w : ℂ)

/-- The terms of the theta function are those of Jacobi's. -/
theorem thetaTerm_fin_one (p : Fin 1 → ℤ) :
    thetaTerm !![τ] 0 0 (fun _ => w) p = jacobiTheta₂_term (p 0) w τ := by
  rw [thetaTerm, jacobiTheta₂_term]
  congr 1
  simp [Matrix.mulVec, dotProduct]
  ring

/-- The theta function is Jacobi's. -/
theorem thetaWithCharacteristic_fin_one :
    thetaWithCharacteristic !![τ] 0 0 (fun _ => w) = jacobiTheta₂ w τ := by
  simp only [thetaWithCharacteristic, thetaTerm_fin_one]
  exact (Equiv.funUnique (Fin 1) ℤ).tsum_eq fun n => jacobiTheta₂_term n w τ

/-- On the imaginary axis the theta function of `τ = i` is positive. -/
theorem jacobiTheta₂_I_ne_zero (t : ℝ) : jacobiTheta₂ (t * Complex.I) Complex.I ≠ 0 := by
  have h0 : ∀ n : ℤ, jacobiTheta₂_term n (t * Complex.I) Complex.I =
      ((Real.exp (-2 * π * n * t - π * n ^ 2) : ℝ) : ℂ) := fun n => by
    rw [jacobiTheta₂_term, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * π * n * t + π * n ^ 2 : ℂ) * Complex.I_sq
  have h1 := (hasSum_jacobiTheta₂_term (t * Complex.I) (τ := Complex.I) (by simp)).summable
  simp only [h0] at h1
  rw [jacobiTheta₂]
  simp only [h0, ← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.2 ((Complex.summable_ofReal.1 h1).tsum_pos
    (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

/-- On the real axis it does not vanish either. -/
theorem jacobiTheta₂_ofReal_ne_zero (t : ℝ) : jacobiTheta₂ t Complex.I ≠ 0 := by
  have h1 : (t : ℂ) / Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.div_I]
    push_cast
    ring
  have h2 : -1 / Complex.I = Complex.I := by
    rw [Complex.div_I]
    ring
  have h3 : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [jacobiTheta₂_functional_equation, h1, h2, h3, Complex.one_cpow, div_one, one_mul]
  exact mul_ne_zero (Complex.exp_ne_zero _) (jacobiTheta₂_I_ne_zero _)

/-- The derivative of the theta function at half the period `τ`. -/
theorem jacobiTheta₂'_half :
    jacobiTheta₂' (τ / 2) τ = -(π * Complex.I) * jacobiTheta₂ (τ / 2) τ := by
  have h := jacobiTheta₂'_add_left' (-(τ / 2)) τ
  rw [jacobiTheta₂'_neg_left, jacobiTheta₂_neg_left, show -(τ / 2) + τ = τ / 2 by ring,
    show τ + 2 * -(τ / 2) = 0 by ring, mul_zero, Complex.exp_zero, one_mul] at h
  linear_combination h / 2

end FurtherTheory

end
