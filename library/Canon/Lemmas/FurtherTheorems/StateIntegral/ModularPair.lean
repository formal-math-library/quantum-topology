/-
Relations between functions of `exp (2 π i τ)` and of `exp (-2 π i / τ)`.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.EulerProduct
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Relations between the two nomes

Functions with the period `1` in the upper half-plane satisfy no relation
`a(τ) h(-1/τ) = τ b(τ) g(-1/τ)`, unless `a` and `b` are zero: the quotient of `h` and `g` would be a
modular form of odd weight for a group that contains `-1`.

## Main results

* `FurtherTheorems.StateIntegral.eq_zero_of_mul_neg_inv`
-/

open Complex Set

namespace FurtherTheorems.StateIntegral

/-- **There is no linear relation** of weight one between functions of `exp (2 π i τ)` and of
`exp (-2 π i / τ)`, not even for small `τ`. -/
theorem eq_zero_of_mul_neg_inv {a b g h : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a {τ | 0 < τ.im}) (hb : DifferentiableOn ℂ b {τ | 0 < τ.im})
    (hg : DifferentiableOn ℂ g {τ | 0 < τ.im}) (hh : DifferentiableOn ℂ h {τ | 0 < τ.im})
    (ha₁ : a.Periodic 1) (hb₁ : b.Periodic 1) (hg₁ : g.Periodic 1) (hh₁ : h.Periodic 1)
    (hg₀ : ∃ τ, 0 < τ.im ∧ g τ ≠ 0) (hh₀ : ∃ τ, 0 < τ.im ∧ h τ ≠ 0) {r : ℝ} (hr : 0 < r)
    (H : ∀ τ : ℂ, 0 < τ.im → ‖τ‖ < r → a τ * h (-τ⁻¹) = τ * b τ * g (-τ⁻¹)) {τ : ℂ}
    (hτ : 0 < τ.im) : a τ = 0 ∧ b τ = 0 := by
  set U : Set ℂ := {τ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hU₀ {τ : ℂ} (hτ : τ ∈ U) : τ ≠ 0 := fun h => by simp [hU, h] at hτ
  have hS : DifferentiableOn ℂ (fun τ : ℂ => -τ⁻¹) U := fun τ hτ =>
    (differentiableAt_inv (hU₀ hτ)).neg.differentiableWithinAt
  have hSU : MapsTo (fun τ : ℂ => -τ⁻¹) U U := fun τ hτ => im_neg_inv_pos hτ
  have hT : DifferentiableOn ℂ (fun τ : ℂ => τ + 1) U := differentiableOn_id.add_const 1
  have hTU : MapsTo (fun τ : ℂ => τ + 1) U U := fun τ hτ => by simpa [hU] using hτ
  have hgS := hg.comp hS hSU
  have hhS := hh.comp hS hSU
  -- the relation holds for all `τ`
  have H (τ : ℂ) (hτ : τ ∈ U) : a τ * h (-τ⁻¹) = τ * b τ * g (-τ⁻¹) := by
    have h0 : AnalyticOnNhd ℂ (fun τ => a τ * h (-τ⁻¹) - τ * b τ * g (-τ⁻¹)) U :=
      ((ha.mul hhS).sub ((differentiableOn_id.mul hb).mul hgS)).analyticOnNhd hUo
    have hz : (r / 2 * I : ℂ) ∈ U := by simp [hU, hr]
    refine sub_eq_zero.1 (h0.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz ?_ hτ)
    filter_upwards [hUo.mem_nhds hz, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(r / 2 * I : ℂ)‖ < r by simp [abs_of_pos hr, hr])] with τ h1 h2
    exact sub_eq_zero.2 (H τ h1 h2)
  -- eliminate `a` and `b`
  let d : ℂ → ℂ := fun τ => (τ + 1) * h (-τ⁻¹) * g (-(τ + 1)⁻¹) - τ * g (-τ⁻¹) * h (-(τ + 1)⁻¹)
  have hd : DifferentiableOn ℂ d U := ((hT.mul hhS).mul (hgS.comp hT hTU)).sub
    ((differentiableOn_id.mul hgS).mul (hhS.comp hT hTU))
  have had (τ : ℂ) (hτ : τ ∈ U) : a τ * d τ = 0 ∧ b τ * d τ = 0 := by
    have h1 := H τ hτ
    have h2 := H (τ + 1) (hTU hτ)
    rw [ha₁, hb₁] at h2
    refine ⟨?_, ?_⟩ <;> simp only [d]
    · linear_combination (τ + 1) * g (-(τ + 1)⁻¹) * h1 - τ * g (-τ⁻¹) * h2
    · linear_combination h (-(τ + 1)⁻¹) * h1 - h (-τ⁻¹) * h2
  -- a relation between `g` and `h` alone, which changes its sign under `-1`
  have hd₀ : ¬ ∀ τ ∈ U, d τ = 0 := fun hd₀ => by
    have h1 (u : ℂ) (hu : u ∈ U) : u * h u * g (-u⁻¹) + g u * h (-u⁻¹) = 0 := by
      have h0 := hU₀ hu
      have h0' := hU₀ (hTU hu)
      have h2 := hd₀ _ (hSU (hTU hu))
      have e : -(-(u + 1)⁻¹ + 1)⁻¹ = -u⁻¹ - 1 := by
        have : -(u + 1)⁻¹ + 1 = u / (u + 1) := by field_simp; ring
        rw [this]
        field_simp
        ring
      simp only [d] at h2
      rw [inv_neg, inv_inv, neg_neg, e, hg₁, hh₁, hg₁.sub_eq, hh₁.sub_eq] at h2
      generalize g (-u⁻¹) = x at *
      generalize h (-u⁻¹) = y at *
      field_simp at h2
      linear_combination h2
    have h2 (u : ℂ) (hu : u ∈ U) : h u * g (-u⁻¹) = 0 := by
      have h0 := hU₀ hu
      have h2 := h1 u hu
      have h3 := h1 _ (hSU hu)
      rw [inv_neg, inv_inv, neg_neg] at h3
      generalize g (-u⁻¹) = x at *
      generalize h (-u⁻¹) = y at *
      field_simp at h3
      have : 2 * u * (h u * x) = 0 := by linear_combination h2 + h3
      simpa [h0] using this
    obtain ⟨x, hx, hgx⟩ := hg₀
    obtain ⟨y, hy, hhy⟩ := hh₀
    rcases (hh.analyticOnNhd hUo).eq_zero_or_eq_zero_of_mul_eq_zero (hgS.analyticOnNhd hUo) h2 hUc
      with h3 | h3
    · exact hhy (h3 y hy)
    · have := h3 _ (hSU hx)
      simp only [Function.comp_apply, inv_neg, inv_inv, neg_neg] at this
      exact hgx this
  exact ⟨((ha.analyticOnNhd hUo).eq_zero_or_eq_zero_of_mul_eq_zero (hd.analyticOnNhd hUo)
      (fun τ hτ => (had τ hτ).1) hUc).resolve_right hd₀ τ hτ,
    ((hb.analyticOnNhd hUo).eq_zero_or_eq_zero_of_mul_eq_zero (hd.analyticOnNhd hUo)
      (fun τ hτ => (had τ hτ).2) hUc).resolve_right hd₀ τ hτ⟩

end FurtherTheorems.StateIntegral
