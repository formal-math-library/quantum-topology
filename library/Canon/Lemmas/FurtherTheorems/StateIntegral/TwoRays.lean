/-
Integrals of holomorphic functions over pairs of rays.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineToRays
import Mathlib.Data.Real.Sign

/-!
# Integrals over two rays

## Main results

* `Supplements.StateIntegral.integral_two_rays_eq`: two rays from one point may be moved to two
  rays from another one, through regions in which the function decays exponentially.
* `Supplements.StateIntegral.integral_bent_line`: a line with both ends turned up consists of two
  rays.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open FurtherTheorems.StateIntegral

open scoped Real

namespace Supplements.StateIntegral

variable {f F : ℂ → ℂ} {s s₁ s₂ : Set ℂ} {p q u v u' v' : ℂ} {C C' c c' : ℝ}

/-- The integrals over a ray as limits of the differences of a primitive. -/
theorem tendsto_primitive (hf : DifferentiableOn ℂ f s)
    (hF : ∀ (p u : ℂ) (R : ℝ), 0 ≤ R → p ∈ s → p + R * u ∈ s →
      ∫ r in (0 : ℝ)..R, f (p + r * u) * u = F (p + R * u) - F p) (hc : 0 < c)
    (hp : ∀ R : ℝ, 0 ≤ R → p + R * u ∈ s)
    (hC : ∀ R : ℝ, 0 ≤ R → ‖f (p + R * u)‖ ≤ C * Real.exp (-c * R)) :
    Tendsto (fun R : ℝ => F (p + R * u) - F p) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), f (p + r * u) * u)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_ray hf hc hp hC).mul_const u) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact hF p u R hR (by simpa using hp 0 le_rfl) (hp R hR)

/-- Two rays between which a function decays exponentially. -/
theorem integral_ray_sub_ray (hf : DifferentiableOn ℂ f s)
    (hF : ∀ (p u : ℂ) (R : ℝ), 0 ≤ R → p ∈ s → p + R * u ∈ s →
      ∫ r in (0 : ℝ)..R, f (p + r * u) * u = F (p + R * u) - F p) (hc : 0 < c)
    (hp : ∀ R : ℝ, 0 ≤ R → p + R * u ∈ s) (hq : ∀ R : ℝ, 0 ≤ R → q + R * v ∈ s)
    (hC : ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      ‖f (p + θ * (q - p) + R * (u + θ * (v - u)))‖ ≤ C * Real.exp (-c * R)) :
    (∫ r in Ioi (0 : ℝ), f (p + r * u) * u) - ∫ r in Ioi (0 : ℝ), f (q + r * v) * v =
      F q - F p := by
  have h1 := tendsto_primitive (C := C) hf hF hc hp fun R hR => by
    simpa using hC R 0 hR le_rfl zero_le_one
  have h2 := tendsto_primitive (C := C) hf hF hc hq fun R hR => by
    simpa using hC R 1 hR zero_le_one le_rfl
  have h0 : Tendsto (fun R : ℝ => F (q + R * v) - F (p + R * u)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => C * (‖q - p‖ * Real.exp (-c * R) +
        ‖v - u‖ * (R * Real.exp (-c * R)))) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc))
      have := ((h2.const_mul ‖q - p‖).add (h1.const_mul ‖v - u‖)).const_mul C
      simp only [mul_zero, add_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id, pow_one]
      rw [← mul_assoc c⁻¹, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc.ne', one_mul, neg_mul]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with R hR
    have := hF (p + R * u) (q - p + R * (v - u)) 1 zero_le_one (hp R hR) (by
      convert! hq R hR using 1
      push_cast
      ring)
    rw [show p + R * u + (1 : ℝ) * (q - p + R * (v - u)) = q + R * v by push_cast; ring] at this
    rw [← this]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-c * R) *
      ‖q - p + R * (v - u)‖) fun r hr => ?_).trans ?_
    · rw [uIoc_of_le zero_le_one] at hr
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show p + R * u + r * (q - p + R * (v - u)) =
        p + r * (q - p) + R * (u + r * (v - u)) by ring]
      exact hC R r hR hr.1.le hr.2
    · have hC0 : 0 ≤ C * Real.exp (-c * R) :=
        (norm_nonneg _).trans (hC R 0 hR le_rfl zero_le_one)
      have : ‖q - p + R * (v - u)‖ ≤ ‖q - p‖ + R * ‖v - u‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_real, Real.norm_of_nonneg hR]
      rw [sub_zero, abs_one, mul_one]
      refine (mul_le_mul_of_nonneg_left this hC0).trans_eq ?_
      ring
  have h3 := (h1.sub h2).add h0
  rw [add_zero] at h3
  refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun R => ?_)
  ring

/-- **Two rays from one point are moved to two rays from another one.** -/
theorem integral_two_rays_eq (h₁ : Convex ℝ s₁) (d₁ : DifferentiableOn ℂ f s₁) (h₂ : Convex ℝ s₂)
    (d₂ : DifferentiableOn ℂ f s₂) (hc : 0 < c) (hc' : 0 < c')
    (p₁ : ∀ R : ℝ, 0 ≤ R → p + R * u ∈ s₁) (q₁ : ∀ R : ℝ, 0 ≤ R → q + R * u' ∈ s₁)
    (p₂ : ∀ R : ℝ, 0 ≤ R → p + R * v ∈ s₂) (q₂ : ∀ R : ℝ, 0 ≤ R → q + R * v' ∈ s₂)
    (b₁ : ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      ‖f (p + θ * (q - p) + R * (u + θ * (u' - u)))‖ ≤ C * Real.exp (-c * R))
    (b₂ : ∀ R θ : ℝ, 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      ‖f (p + θ * (q - p) + R * (v + θ * (v' - v)))‖ ≤ C' * Real.exp (-c' * R)) :
    (∫ r in Ioi (0 : ℝ), f (p + r * v) * v) - (∫ r in Ioi (0 : ℝ), f (p + r * u) * u) =
      (∫ r in Ioi (0 : ℝ), f (q + r * v') * v') - ∫ r in Ioi (0 : ℝ), f (q + r * u') * u' := by
  obtain ⟨F₁, hF₁⟩ := exists_integral_segment h₁ d₁
  obtain ⟨F₂, hF₂⟩ := exists_integral_segment h₂ d₂
  have e₁ := integral_ray_sub_ray d₁ hF₁ hc p₁ q₁ b₁
  have e₂ := integral_ray_sub_ray d₂ hF₂ hc' p₂ q₂ b₂
  have m₁ := hF₁ p (q - p) 1 zero_le_one (by simpa using p₁ 0 le_rfl) (by simpa using q₁ 0 le_rfl)
  have m₂ := hF₂ p (q - p) 1 zero_le_one (by simpa using p₂ 0 le_rfl) (by simpa using q₂ 0 le_rfl)
  rw [ofReal_one, one_mul, add_sub_cancel] at m₁ m₂
  linear_combination e₂ - e₁ + m₁ - m₂

/-- **A line with both ends turned up** consists of two rays. -/
theorem integral_bent_line {ε δ : ℝ}
    (hf : Integrable fun t : ℝ => f (t + (ε + δ * |t|) * I) * (1 + δ * t.sign * I)) :
    ∫ t : ℝ, f (t + (ε + δ * |t|) * I) * (1 + δ * t.sign * I) =
      (∫ r in Ioi (0 : ℝ), f (ε * I + r * (1 + δ * I)) * (1 + δ * I)) -
        ∫ r in Ioi (0 : ℝ), f (ε * I + r * (-1 + δ * I)) * (-1 + δ * I) := by
  have h := integral_comp_neg_Ioi 0 fun t : ℝ =>
    f (t + (ε + δ * |t|) * I) * (1 + δ * t.sign * I)
  rw [neg_zero] at h
  rw [← intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn (b := 0), ← h,
    add_comm, sub_eq_add_neg, ← integral_neg]
  congr 1 <;>
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_ <;>
    have ht : 0 < t := ht
  · simp only [abs_of_pos ht, Real.sign_of_pos ht, ofReal_one]
    ring_nf
  · simp only [abs_neg, abs_of_pos ht, Real.sign_of_neg (neg_neg_of_pos ht)]
    push_cast
    ring_nf

end Supplements.StateIntegral

end
