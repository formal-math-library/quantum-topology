/-
Radially symmetric vortices in terms of the square of the radius.
-/
import Canon.Lemmas.Links3.Gauge.RadialVortex

/-!
# Radial vortices

`SeibergWitten.SolidTorus.IsRadialVortex q N v w` writes a radially symmetric vortex of degree `N`
on the plane in terms of `σ = r²`: the squared norm of the section is `σ ^ N exp (v σ)`, the form is
`-w σ` and the metric is `4 q σ |dz|²`.  These are the official radially symmetric vortices.  The
official definition has no condition on the order of the zero of the section at the origin; if the
metric is bounded there, it follows from the other conditions.

## Main results

* `Published3.Links.RadialVortex.isRadialVortex_iff`: the equations of the proofs for given `v` and
  `w` are the official ones.
* `Published3.Links.RadialVortex.isRadialVortex_iff_exists`: every official vortex is of this form.
-/

open Set Filter Topology

namespace Published3.Links.RadialVortex

open Published3.Gauge SeibergWitten

variable {N : ℕ}

/-- The equations of a radially symmetric vortex depend only on the values at positive radii. -/
theorem isRadialVortex_congr {ρ ρ' f f' a a' : ℝ → ℝ} (h : IsRadialVortex ρ N f a)
    (hρ : EqOn ρ' ρ (Ioi 0)) (hf : EqOn f' f (Ioi 0)) (ha : EqOn a' a (Ioi 0)) :
    IsRadialVortex ρ' N f' a' where
  hasDerivAt_section r hr := by
    rw [hf hr, ha hr]
    exact (h.hasDerivAt_section r hr).congr_of_eventuallyEq
      (hf.eventuallyEq_of_mem (Ioi_mem_nhds hr))
  hasDerivAt_form r hr := by
    rw [hf hr, hρ hr]
    exact (h.hasDerivAt_form r hr).congr_of_eventuallyEq (ha.eventuallyEq_of_mem (Ioi_mem_nhds hr))
  tendsto_zero := h.tendsto_zero.congr' (ha.symm.eventuallyEq_of_mem self_mem_nhdsWithin)
  tendsto_one := h.tendsto_one.congr' (hf.symm.eventuallyEq_of_mem (Ioi_mem_atTop 0))

/-- **The equations agree.**  The functions `v` and `w` of `σ = r²` are a radial vortex of the
proofs exactly when `v` is continuous at the origin and the section `r ^ N exp (v (r²) / 2)` and the
form `-w (r²)` are those of an official radially symmetric vortex for the metric `4 q (r²)`. -/
theorem isRadialVortex_iff {q v w : ℝ → ℝ} : SolidTorus.IsRadialVortex q N v w ↔
    ContinuousWithinAt v (Ici 0) 0 ∧ IsRadialVortex (fun r => 4 * q (r ^ 2)) N
      (fun r => r ^ N * Real.exp (v (r ^ 2) / 2)) fun r => -w (r ^ 2) := by
  refine ⟨fun h => ⟨h.continuousWithinAt, isRadialVortex_of_sq h⟩, fun ⟨h0, h⟩ => ?_⟩
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.continuous_sqrt.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hr => Real.sqrt_pos.2 hr)
  refine ⟨h0, fun σ hσ => ?_, fun σ hσ => ?_, ?_, ?_⟩
  · have hs := Real.sqrt_pos.2 hσ
    have h1 := (HasDerivAt.comp σ (h.hasDerivAt_log hs) (Real.hasDerivAt_sqrt hσ.ne')).const_mul 2
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hσ] with t ht
      have ht' := Real.sqrt_pos.2 ht
      simp only [Function.comp_apply]
      rw [Real.log_mul (pow_pos ht' N).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
        Real.sq_sqrt (le_of_lt ht)]
      ring
    · have h2 := Real.mul_self_sqrt hσ.le
      rw [Real.sq_sqrt hσ.le]
      field_simp
      linear_combination (-w σ) * h2
  · have hs := Real.sqrt_pos.2 hσ
    refine (((HasDerivAt.comp σ (h.hasDerivAt_form _ hs)
      (Real.hasDerivAt_sqrt hσ.ne')).neg).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hσ] with t ht
      simp [Real.sq_sqrt (le_of_lt ht)]
    · rw [sq_pow_mul_exp, Real.sq_sqrt hσ.le]
      field_simp
      ring
  · refine (by simpa using (h.tendsto_zero.comp hsqrt).neg : Tendsto _ _ _).congr' ?_
    exact eventually_nhdsWithin_of_forall fun σ hσ => by simp [Real.sq_sqrt (le_of_lt hσ)]
  · have h1 := (h.tendsto_one.comp Real.tendsto_sqrt_atTop).pow 2
    rw [one_pow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    simp only [Function.comp_apply]
    rw [sq_pow_mul_exp, Real.sq_sqrt hσ.le]

/-- **Every vortex is of this form.**  If the metric is bounded at the origin, then `f` and `a` are
the functions of an official radially symmetric vortex exactly when they come from a radial vortex
of the proofs. -/
theorem isRadialVortex_iff_exists {ρ f a : ℝ → ℝ} {C : ℝ} (hC : ∀ᶠ r in 𝓝[>] 0, |ρ r| ≤ C) :
    IsRadialVortex ρ N f a ↔
      ∃ v w : ℝ → ℝ, SolidTorus.IsRadialVortex (fun σ => ρ (Real.sqrt σ) / 4) N v w ∧
        ∀ r, 0 < r → f r = r ^ N * Real.exp (v (r ^ 2) / 2) ∧ a r = -w (r ^ 2) := by
  refine ⟨fun h => h.exists_isRadialVortex_sq hC, fun ⟨v, w, h, hfa⟩ => ?_⟩
  refine isRadialVortex_congr (isRadialVortex_of_sq h) (fun r hr => ?_) (fun r hr => (hfa r hr).1)
    fun r hr => (hfa r hr).2
  rw [Real.sqrt_sq (le_of_lt hr), mul_div_cancel₀ _ four_ne_zero]

end Published3.Links.RadialVortex
