/-
Oscillating deformations of the log-normal weight that keep all integer moments.
-/
import Canon.Lemmas.ChernSimons.StieltjesWigert
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Stieltjes family of weights with equal moments

For integers `c` and `m` the Gaussian `exp (-x² / (2 g) + c x)` is orthogonal on the line to
`sin (π m x / g)`, so multiplying the sinh-Gaussian integrand by the factors
`1 + θ sin (π m vᵢ / g)` leaves its integral unchanged.

* `FurtherTheory.StieltjesFamily.integral_oscillating_gaussian`: the statement on the line.
* `FurtherTheory.StieltjesFamily.integral_deformed_integrand`: the statement on `ℝ^N`.
-/

open Complex Finset MeasureTheory
open scoped Real

namespace FurtherTheory.StieltjesFamily

/-- Shifting the linear exponent of a Gaussian integral by `± π m i / g` gives equal values when
the exponent and `m` are integers. -/
theorem integral_gaussian_shift_eq {g : ℂ} (hg : 0 < g.re) (c m : ℤ) :
    ∫ x : ℝ, exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) + π * m / g * I) * x + 0) =
      ∫ x : ℝ, exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) - π * m / g * I) * x + 0) := by
  have hb : (-(2 * g)⁻¹).re < 0 := by
    simpa using SinhGaussian.re_inv_two_mul_pos hg
  have hg0 : g ≠ 0 := fun h => by simp [h] at hg
  rw [integral_cexp_quadratic hb, integral_cexp_quadratic hb]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨c * m, ?_⟩
  push_cast
  field_simp
  ring

/-- The factor `1 + θ sin (π m x / g)` does not change the Gaussian integral with an integral
linear exponent. -/
theorem integral_oscillating_gaussian {g : ℂ} (hg : 0 < g.re) (c m : ℤ) (θ : ℂ) :
    ∫ x : ℝ, (1 + θ * sin (π * m * x / g)) * exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) =
      ∫ x : ℝ, exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) := by
  set ep : ℝ → ℂ := fun x =>
    exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) + π * m / g * I) * x + 0)
  set em : ℝ → ℂ := fun x =>
    exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) - π * m / g * I) * x + 0)
  have hp : Integrable ep := integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) _ _
  have hm : Integrable em := integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) _ _
  have h0 : Integrable fun x : ℝ => exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) := by
    simpa using integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) (c : ℂ) 0
  have e : ∀ x : ℝ,
      (1 + θ * sin (π * m * x / g)) * exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) =
        exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) + θ * (I / 2) * (em x - ep x) := fun x => by
    have e1 : em x = exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) * exp (-(π * m * x / g) * I) := by
      rw [← exp_add]
      simp only [em]
      congr 1
      ring
    have e2 : ep x = exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) * exp ((π * m * x / g) * I) := by
      rw [← exp_add]
      simp only [ep]
      congr 1
      ring
    rw [e1, e2, Complex.sin]
    ring
  simp only [e]
  have hd : Integrable fun x => θ * (I / 2) * (em x - ep x) := (hm.sub hp).const_mul _
  rw [integral_add h0 hd, integral_const_mul, integral_sub hm hp,
    integral_gaussian_shift_eq hg c m, sub_self, mul_zero, add_zero]

/-- The deformed Gaussian is integrable. -/
theorem integrable_oscillating_gaussian {g : ℂ} (hg : 0 < g.re) (c m : ℤ) (θ : ℂ) :
    Integrable fun x : ℝ =>
      (1 + θ * sin (π * m * x / g)) * exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) := by
  have e : (fun x : ℝ =>
      (1 + θ * sin (π * m * x / g)) * exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x)) = fun x : ℝ =>
      exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + (c : ℂ) * x + 0) + θ * (I / 2) *
        (exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) - π * m / g * I) * x + 0) -
          exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) + π * m / g * I) * x + 0)) := by
    funext x
    rw [add_zero, show -(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) - π * m / g * I) * x + 0 =
        (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) + -(π * m * x / g) * I by ring,
      show -(2 * g)⁻¹ * (x : ℂ) ^ 2 + ((c : ℂ) + π * m / g * I) * x + 0 =
        (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + c * x) + (π * m * x / g) * I by ring,
      exp_add _ (-(π * m * x / g) * I), exp_add _ (π * m * x / g * I), Complex.sin]
    ring
  rw [e]
  exact (integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) _ _).add
    (((integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) _ _).sub
      (integrable_cexp_quadratic (SinhGaussian.re_inv_two_mul_pos hg) _ _)).const_mul _)

/-- The deformed sinh-Gaussian integrand with an integral shift has the undeformed integral. -/
theorem integral_deformed_integrand {N : ℕ} {g : ℂ} (hg : 0 < g.re) (M m : ℤ) (θ : ℂ) :
    ∫ v : Fin N → ℝ, (∏ i, (1 + θ * sin (π * m * v i / g))) * SinhGaussian.integrand g M v =
      ∫ v : Fin N → ℝ, SinhGaussian.integrand g M v := by
  set c : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) → Fin N → ℤ := fun σ τ i =>
    (σ i : ℤ) + (τ i : ℤ) - ((N : ℤ) - 1) + M with hc
  set f : ℂ → ℤ → ℝ → ℂ := fun t k x =>
    (1 + t * sin (π * m * x / g)) * exp (-(2 * g)⁻¹ * (x : ℂ) ^ 2 + k * x) with hf
  have hterm : ∀ (t : ℂ) σ τ (v : Fin N → ℝ),
      (∏ i, (1 + t * sin (π * m * v i / g))) * SinhGaussian.term g M σ τ v =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, f t (c σ τ i) (v i) := fun t σ τ v => by
    simp only [hf, Finset.prod_mul_distrib, ← exp_sum, SinhGaussian.term]
    have e : -(2 * g)⁻¹ * ∑ i, (v i : ℂ) ^ 2 +
        ∑ i, (SinhGaussian.centred (σ i) + SinhGaussian.centred (τ i) + M) * (v i : ℂ) =
        ∑ i, (-(2 * g)⁻¹ * (v i : ℂ) ^ 2 + (c σ τ i : ℂ) * (v i : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc, SinhGaussian.centred]
      push_cast
      ring
    rw [e]
    ring
  have hsum : ∀ t : ℂ, ∫ v : Fin N → ℝ,
      (∏ i, (1 + t * sin (π * m * v i / g))) * SinhGaussian.integrand g M v =
        ∑ σ, ∑ τ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, ∫ x : ℝ, f t (c σ τ i) x := fun t => by
    have hint : ∀ σ τ, Integrable fun v : Fin N → ℝ =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, f t (c σ τ i) (v i) := fun σ τ => by
      refine (Integrable.fintype_prod fun i => ?_).const_mul _
      exact integrable_oscillating_gaussian hg (c σ τ i) m t
    simp only [SinhGaussian.integrand_eq_sum, Finset.mul_sum, hterm]
    rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint σ τ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun τ _ => hint σ τ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun i => f t (c σ τ i)]
  have h0 := hsum 0
  simp only [zero_mul, add_zero, Finset.prod_const_one, one_mul, hf] at h0
  rw [hsum θ, h0]
  simp only [hf, integral_oscillating_gaussian hg]

end FurtherTheory.StieltjesFamily
