/-
The boundary term of the variation formula of Kirk and Klassen.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The boundary term of the variation formula

The boundary term of the variation formula is the integral of `α β' - β α'` for smooth complex
functions `α`, `β` on `[0, 1]`.

* `Gauge.intervalIntegral_mul_sub_mul`: it is `-2 ∫ β α'` and the change of `α β`.
* `Gauge.boundaryTerm_sub_conj`: its imaginary and real part, less the change of `ᾱ β`, in the
  logarithms `2 π i α` and `-2 π i β`.
-/

open scoped ComplexConjugate ContDiff

open Set MeasureTheory

noncomputable section

namespace Gauge

variable {α β : ℝ → ℂ}

/-- The derivative within `[0, 1]` has the same integrals as the derivative. -/
theorem intervalIntegral_derivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → ℂ → ℂ → E) :
    ∫ t in (0 : ℝ)..1, F t (derivWithin α (Icc 0 1) t) (derivWithin β (Icc 0 1) t) =
      ∫ t in (0 : ℝ)..1, F t (deriv α t) (deriv β t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- The integral over `[0, 1]` of the derivative of a product. -/
theorem intervalIntegral_derivWithin_mul (hα : ContDiffOn ℝ ∞ α (Icc 0 1))
    (hβ : ContDiffOn ℝ ∞ β (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, (derivWithin α (Icc 0 1) t * β t + α t * derivWithin β (Icc 0 1) t) =
      α 1 * β 1 - α 0 * β 0 := by
  have h : ∀ {γ : ℝ → ℂ}, ContDiffOn ℝ ∞ γ (Icc 0 1) →
      (∀ t ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt γ (derivWithin γ (Icc 0 1) t) (uIcc 0 1) t) ∧
        IntervalIntegrable (derivWithin γ (Icc 0 1)) volume 0 1 := fun hγ => by
    rw [uIcc_of_le zero_le_one]
    exact ⟨fun t ht => (hγ.differentiableOn (by simp) t ht).hasDerivWithinAt,
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
        (by simp)).intervalIntegrable_of_Icc zero_le_one⟩
  exact intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt (h hα).1 (h hβ).1 (h hα).2
    (h hβ).2

/-- Integration by parts for the boundary term. -/
theorem intervalIntegral_mul_sub_mul (hα : ContDiffOn ℝ ∞ α (Icc 0 1))
    (hβ : ContDiffOn ℝ ∞ β (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, (α t * derivWithin β (Icc 0 1) t - β t * derivWithin α (Icc 0 1) t) =
      -2 * (∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 - α 0 * β 0 := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hα' := hα.continuousOn_derivWithin hu (by simp)
  have hβ' := hβ.continuousOn_derivWithin hu (by simp)
  rw [add_sub_assoc, ← intervalIntegral_derivWithin_mul hα hβ,
    ← intervalIntegral_derivWithin (β := β) fun t a _ => β t * a,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun t _ => by ring
  · exact (continuousOn_const.mul (hβ.continuousOn.mul hα')).intervalIntegrable_of_Icc zero_le_one
  · exact ((hα'.mul hβ.continuousOn).add (hα.continuousOn.mul hβ')).intervalIntegrable_of_Icc
      zero_le_one

/-- The boundary term less the change of `ᾱ β`, in the logarithms `2 π i α` and `-2 π i β`. -/
theorem boundaryTerm_sub_conj {logm logl : ℝ → ℂ} (hα : ContDiffOn ℝ ∞ α (Icc 0 1))
    (hβ : ContDiffOn ℝ ∞ β (Icc 0 1)) (hm : ∀ t, logm t = 2 * Real.pi * Complex.I * α t)
    (hl : ∀ t, logl t = -(2 * Real.pi * Complex.I * β t)) {Δ : ℂ}
    (hΔ : Δ = (∫ t in (0 : ℝ)..1,
        (α t * derivWithin β (Icc 0 1) t - β t * derivWithin α (Icc 0 1) t)) -
      (conj (α 1) * β 1 - conj (α 0) * β 0)) :
    4 * Real.pi ^ 2 * Δ.im = 2 * (∫ t in (0 : ℝ)..1,
      -(logl t).re * (deriv logm t).im + (logm t).re * (deriv logl t).im) ∧
    -2 * Δ.re = -(1 / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1,
      (logm t).re * (deriv logl t).re + (logl t).im * (deriv logm t).im := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hα' := hα.continuousOn_derivWithin hu (by simp)
  have hβ' := hβ.continuousOn_derivWithin hu (by simp)
  have hc : ContDiffOn ℝ ∞ (fun t => conj (α t)) (Icc 0 1) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hα
  have hc' := hc.continuousOn_derivWithin hu (by simp)
  have h₁ : IntervalIntegrable (fun t => α t * derivWithin β (Icc 0 1) t -
      β t * derivWithin α (Icc 0 1) t) volume 0 1 :=
    ((hα.continuousOn.mul hβ').sub (hβ.continuousOn.mul hα')).intervalIntegrable_of_Icc zero_le_one
  have h₂ : IntervalIntegrable (fun t => derivWithin (fun t => conj (α t)) (Icc 0 1) t * β t +
      conj (α t) * derivWithin β (Icc 0 1) t) volume 0 1 :=
    ((hc'.mul hβ.continuousOn).add (hc.continuousOn.mul hβ')).intervalIntegrable_of_Icc zero_le_one
  have hd : ∀ t, derivWithin (fun t => conj (α t)) (Icc 0 1) t = conj (derivWithin α (Icc 0 1) t) :=
    fun t => derivWithin.star
  have hm' : ∀ t, deriv logm t = 2 * Real.pi * Complex.I * deriv α t := fun t => by
    rw [funext hm, deriv_const_mul_field]
  have hl' : ∀ t, deriv logl t = -(2 * Real.pi * Complex.I * deriv β t) := fun t => by
    rw [funext hl, deriv.fun_neg, deriv_const_mul_field]
  rw [← intervalIntegral_derivWithin_mul hc hβ, ← intervalIntegral.integral_sub h₁ h₂] at hΔ
  refine ⟨?_, ?_⟩
  · rw [hΔ, ← RCLike.im_eq_complex_im, ← intervalIntegral.intervalIntegral_im (h₁.sub h₂),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp only [hm', hl', hm, hl]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_)
      (intervalIntegral_derivWithin (α := α) (β := β) fun t a b =>
        2 * (-(-(2 * Real.pi * Complex.I * β t)).re * (2 * Real.pi * Complex.I * a).im +
          (2 * Real.pi * Complex.I * α t).re * (-(2 * Real.pi * Complex.I * b)).im))
    simp [hd]
    ring
  · rw [hΔ, ← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re (h₁.sub h₂),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp only [hm', hl', hm, hl]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_)
      (intervalIntegral_derivWithin (α := α) (β := β) fun t a b =>
        -(1 / Real.pi ^ 2) * ((2 * Real.pi * Complex.I * α t).re *
          (-(2 * Real.pi * Complex.I * b)).re +
            (-(2 * Real.pi * Complex.I * β t)).im * (2 * Real.pi * Complex.I * a).im))
    have := Real.pi_ne_zero
    simp [hd]
    field_simp
    ring

end Gauge
