/-
The singular points of a family of exponential series and the ratios of its prefactors.
-/
import Canon.KnotResurgence.Stokes

/-!
# Singular points and exponential prefactors

A singular point `ι` of the Borel plane of `φ_σ` belongs to a translate `q̃^k Φ_σ'` of another
exponential series of the family: `exp (-ι / τ)` is the factor by which the exponential prefactor
of the translate differs from that of `Φ_σ`.

## Main results

* `Resurgence.ExponentialFamily.exp_mul_exp_neg_singularPoint_div`
* `Resurgence.ExponentialFamily.eq_singularPoint_iff`: this fixes the singular point.
-/

open Complex
open scoped Real

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- **The singular point of a translate.**  With `q̃ = exp (-2 π i / τ)`, the prefactor
`exp (V_σ / (2 π i τ))` of `Φ_σ` times `exp (-ι / τ)`, `ι` the singular point for `σ`, `σ'` and `k`,
is the prefactor `q̃^k exp (V_σ' / (2 π i τ))` of `q̃^k Φ_σ'`. -/
theorem exp_mul_exp_neg_singularPoint_div (σ σ' : J) (k : ℤ) (τ : ℂ) :
    exp (F.action σ / (2 * π * I * τ)) * exp (-F.singularPoint σ σ' k / τ) =
      exp (-(2 * π * I) / τ) ^ k * exp (F.action σ' / (2 * π * I * τ)) := by
  rw [← exp_int_mul, ← exp_add, ← exp_add, singularPoint]
  congr 1
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · field_simp
    ring

/-- **The singular point is the difference of the exponents.**  It is the only number `ι` for which,
at all `τ`, the factor `exp (-ι / τ)` leads from the prefactor of `Φ_σ` to that of `q̃^k Φ_σ'`. -/
theorem eq_singularPoint_iff (σ σ' : J) (k : ℤ) (ι : ℂ) :
    ι = F.singularPoint σ σ' k ↔ ∀ τ ≠ 0,
      exp (F.action σ / (2 * π * I * τ)) * exp (-ι / τ) =
        exp (-(2 * π * I) / τ) ^ k * exp (F.action σ' / (2 * π * I * τ)) := by
  refine ⟨fun h τ _ => h ▸ F.exp_mul_exp_neg_singularPoint_div σ σ' k τ, fun h => ?_⟩
  by_contra hne
  have hd : F.singularPoint σ σ' k - ι ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hπ : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have h1 := mul_left_cancel₀ (exp_ne_zero _) ((h _ (div_ne_zero hd hπ)).trans
    (F.exp_mul_exp_neg_singularPoint_div σ σ' k _).symm)
  have h2 : exp (π * I) = 1 := by
    rw [← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub] at h1
    convert h1 using 2
    field_simp
    ring
  norm_num [exp_pi_mul_I] at h2

end Resurgence.ExponentialFamily
