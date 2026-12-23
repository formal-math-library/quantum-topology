/-
The derivative `∂̄` of functions of two complex variables.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Functions of two complex variables

A smooth function of two complex variables that is holomorphic in each is holomorphic, and the
derivative `∂̄` in one variable of a function holomorphic in the other one is holomorphic in it.

## Main results

* `FurtherTheory.Faithful.differentiableAt_prod_of_dzbar_eq_zero`
* `FurtherTheory.Faithful.differentiableAt_dzbar_snd`
* `FurtherTheory.Faithful.eventually_differentiableAt_of_ne`
-/

open Complex Filter Topology LowDimensionalTopology.TwistedHodge
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℂ × ℂ → V} {z w : ℂ}

/-- The derivative of a function of two variables in terms of the derivatives in each. -/
theorem fderiv_prod_apply (hF : DifferentiableAt ℝ F (z, w)) (a b : ℂ) :
    fderiv ℝ F (z, w) (a, b) =
      fderiv ℝ (fun y => F (y, w)) z a + fderiv ℝ (fun v => F (z, v)) w b := by
  have h1 := hF.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const w z))
  have h2 := hF.hasFDerivAt.comp w ((hasFDerivAt_const z w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
  have e1 : fderiv ℝ (fun y => F (y, w)) z = _ := h1.fderiv
  have e2 : fderiv ℝ (fun v => F (z, v)) w = _ := h2.fderiv
  rw [e1, e2]
  simp [← map_add]

/-- **A smooth function that is holomorphic in each of two variables is holomorphic.** -/
theorem differentiableAt_prod_of_dzbar_eq_zero (hF : DifferentiableAt ℝ F (z, w))
    (h1 : dzbar (fun y => F (y, w)) z = 0) (h2 : dzbar (fun v => F (z, v)) w = 0) :
    DifferentiableAt ℂ F (z, w) := by
  refine (hasFDerivAt_of_restrictScalars (f' := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
    (dz (fun y => F (y, w)) z) + (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight
      (dz (fun v => F (z, v)) w)) ℝ hF.hasFDerivAt (ContinuousLinearMap.ext fun v => ?_)
    ).differentiableAt
  rw [show v = (v.1, v.2) from rfl, fderiv_prod_apply hF, fderiv_apply_eq_dz, fderiv_apply_eq_dz,
    h1, h2]
  simp

/-- **The derivative `∂̄` in the second variable** of a function that is holomorphic in the first
one is holomorphic in the first one. -/
theorem differentiableAt_dzbar_snd (hF : ContDiffAt ℝ ∞ F (z, w))
    (h0 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), dzbar (fun y => F (y, p.2)) p.1 = 0) :
    DifferentiableAt ℂ (fun y => dzbar (fun v => F (y, v)) w) z := by
  have hd : ∀ᶠ p in 𝓝 (z, w), DifferentiableAt ℝ F p :=
    ((hF.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by simp)
  let ξ : (ℂ × ℂ) × ℂ × ℂ := ((2⁻¹, 0), (2⁻¹ * I, 0))
  let η : (ℂ × ℂ) × ℂ × ℂ := ((0, 2⁻¹), (0, 2⁻¹ * I))
  have e0 : ∀ L : ℂ →L[ℝ] V, L 2⁻¹ + I • L (2⁻¹ * I) = (2⁻¹ : ℂ) • (L 1 + I • L I) := fun L => by
    have h1 : L 2⁻¹ = (2⁻¹ : ℂ) • L 1 := by
      have := L.map_smul (2⁻¹ : ℝ) 1
      simpa [← Complex.coe_smul] using this
    have h2 : L (2⁻¹ * I) = (2⁻¹ : ℂ) • L I := by
      have := L.map_smul (2⁻¹ : ℝ) I
      simpa [← Complex.coe_smul] using this
    rw [h1, h2, smul_add, smul_comm I]
  have e1 : ∀ {f : ℂ × ℂ → V} {y v : ℂ}, DifferentiableAt ℝ f (y, v) →
      cderiv ξ f (y, v) = dzbar (fun y => f (y, v)) y := fun hf => by
    rw [cderiv, fderiv_prod_apply hf, fderiv_prod_apply hf, map_zero, add_zero, add_zero, e0, dzbar]
  have e2 : ∀ {f : ℂ × ℂ → V} {y v : ℂ}, DifferentiableAt ℝ f (y, v) →
      cderiv η f (y, v) = dzbar (fun v => f (y, v)) v := fun hf => by
    rw [cderiv, fderiv_prod_apply hf, fderiv_prod_apply hf, map_zero, zero_add, zero_add, e0, dzbar]
  have h1 : ContDiffAt ℝ ∞ (cderiv η F) (z, w) := contDiffAt_cderiv hF
  have h2 : (fun y => dzbar (fun v => F (y, v)) w) =ᶠ[𝓝 z] fun y => cderiv η F (y, w) := by
    have hc : ContinuousAt (fun y : ℂ => (y, w)) z := by fun_prop
    filter_upwards [hc.eventually hd] with y hy
    exact (e2 hy).symm
  have h3 : DifferentiableAt ℝ (fun y => cderiv η F (y, w)) z :=
    (h1.differentiableAt (by simp)).comp z (f := fun y : ℂ => (y, w)) (by fun_prop)
  refine (differentiableAt_of_dzbar_eq_zero h3 ?_).congr_of_eventuallyEq h2
  rw [← e1 (h1.differentiableAt (by simp)), cderiv_comm hF, cderiv_congr (g := fun _ => 0),
    cderiv_const]
  filter_upwards [hd, h0] with p hp hp0
  rw [← hp0]
  exact e1 hp

/-- The derivatives `∂̄` in the two variables are continuous. -/
theorem continuousAt_dzbar_prod {x : ℂ × ℂ} (hF : ContDiffAt ℝ 1 F x) :
    ContinuousAt (fun p : ℂ × ℂ => dzbar (fun y => F (y, p.2)) p.1) x ∧
      ContinuousAt (fun p : ℂ × ℂ => dzbar (fun v => F (p.1, v)) p.2) x := by
  have hd : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ F p :=
    (hF.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have h1 : ContinuousAt (fderiv ℝ F) x := (hF.fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : ∀ u v : ℂ × ℂ,
      ContinuousAt (fun p => (2⁻¹ : ℂ) • (fderiv ℝ F p u + I • fderiv ℝ F p v)) x := fun u v =>
    ((h1.clm_apply continuousAt_const).add
      ((h1.clm_apply continuousAt_const).const_smul I)).const_smul _
  refine ⟨(h2 (1, 0) (I, 0)).congr (hd.mono fun p hp => ?_),
    (h2 (0, 1) (0, I)).congr (hd.mono fun p hp => ?_)⟩ <;>
  · beta_reduce
    rw [fderiv_prod_apply hp, fderiv_prod_apply hp, map_zero]
    simp only [add_zero, zero_add]
    rfl

/-- **A smooth function that is holomorphic off the diagonal is holomorphic.** -/
theorem eventually_differentiableAt_of_ne {x : ℂ × ℂ} (hF : ContDiffAt ℝ 1 F x)
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 x, p.1 ≠ p.2 → DifferentiableAt ℂ F p) :
    ∀ᶠ p in 𝓝 x, DifferentiableAt ℂ F p := by
  filter_upwards [hF.eventually (by simp), eventually_eventually_nhds.2 h] with p hp hp'
  by_cases hne : p.1 = p.2
  · obtain ⟨a, b⟩ := p
    obtain rfl : a = b := hne
    have t : Tendsto (fun y : ℂ => (y, a)) (𝓝[≠] a) (𝓝 (a, a)) :=
      (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ y : ℂ in 𝓝[≠] a, DifferentiableAt ℂ F (y, a) := by
      filter_upwards [t.eventually hp', self_mem_nhdsWithin] with y hy hya using hy hya
    obtain ⟨c1, c2⟩ := continuousAt_dzbar_prod hp
    refine differentiableAt_prod_of_dzbar_eq_zero (hp.differentiableAt (by simp)) ?_ ?_
    · refine tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp t) tendsto_const_nhds
        (h1.mono fun y hy => dzbar_eq_zero_of_differentiableAt ?_)
      exact hy.comp y (f := fun y : ℂ => (y, a)) (by fun_prop)
    · refine tendsto_nhds_unique_of_eventuallyEq (c2.tendsto.comp t) tendsto_const_nhds
        (h1.mono fun y hy => dzbar_eq_zero_of_differentiableAt ?_)
      exact hy.comp a (f := fun v : ℂ => (y, v)) (by fun_prop)
  · exact hp'.self_of_nhds hne

end FurtherTheory.Faithful

end
