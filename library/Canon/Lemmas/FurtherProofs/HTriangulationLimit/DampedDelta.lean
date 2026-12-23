import Canon.Lemmas.QuantumTeichmuller.FourierDelta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Damped integrals with a delta function

An integral in which one variable occurs only in a phase, linearly, is damped by a Gaussian of a
positive semidefinite quadratic form of all variables.  As the damping disappears, the variable in
the phase is replaced by the condition that its coefficient is zero.

## Main results

* `FurtherProofs.HTriangulationLimit.tendsto_integral_gaussian_family`
* `FurtherProofs.HTriangulationLimit.tendsto_integral_damped`
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace FurtherProofs.HTriangulationLimit

/-- Gaussians of total mass one that shrink to the origin reproduce the limit at the origin of a
bounded family of continuous functions. -/
theorem tendsto_integral_gaussian_family {h : ℝ → ℝ → ℂ} (hm : ∀ ε, 0 < ε → Continuous (h ε))
    {M : ℝ} (hM : ∀ ε, 0 < ε → ∀ v, ‖h ε v‖ ≤ M) {c : ℂ}
    (hc : Tendsto (fun q : ℝ × ℝ => h q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 c)) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ,
      ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) * h ε v) (𝓝[>] 0) (𝓝 c) := by
  set F : ℝ → ℝ → ℂ := fun ε u =>
    h ε (√ε * u) * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) : ℝ) : ℂ)
  have hkey : ∀ ε : ℝ, 0 < ε → ∫ v : ℝ,
      ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) * h ε v = ∫ u, F ε u := fun ε hε => by
    set G : ℝ → ℂ := fun v => ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) * h ε v
    have hs : 0 < √ε := Real.sqrt_pos.2 hε
    have hF : F ε = fun u => √ε • G (√ε * u) := by
      funext u
      simp only [F, G, real_smul]
      rw [mul_pow, Real.sq_sqrt hε.le, ← mul_assoc (π ^ 2 / ε), div_mul_cancel₀ _ hε.ne',
        show √π = √ε * √(π / ε) by rw [← Real.sqrt_mul hε.le, mul_div_cancel₀ _ hε.ne']]
      push_cast
      ring
    rw [hF, integral_smul, Measure.integral_comp_mul_left, smul_smul, abs_inv, abs_of_pos hs,
      mul_inv_cancel₀ hs.ne', one_smul]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hkey ε hε).symm) ?_
  have hval : ∫ u : ℝ, c * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) : ℝ) : ℂ) = c := by
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul]
    simp only [← neg_mul]
    rw [integral_gaussian, ← Real.sqrt_mul Real.pi_pos.le,
      show π * (π / π ^ 2) = 1 by field_simp, Real.sqrt_one, ofReal_one, mul_one]
  rw [← hval]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (√π * Real.exp (-π ^ 2 * u ^ 2)))
    (eventually_nhdsWithin_of_forall fun ε hε => ?_) ?_
    (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _)
    (Eventually.of_forall fun u => ?_)
  · exact (Continuous.mul ((hm ε hε).comp (by fun_prop)) (by fun_prop)).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_mul (π ^ 2)]
    exact mul_le_mul_of_nonneg_right (hM ε hε _) (by positivity)
  · have h2 : Tendsto (fun ε : ℝ => √ε * u) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun ε : ℝ => √ε * u).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact (hc.comp (tendsto_id.prodMk h2)).mul_const _

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [SFinite μ]

/-- **A variable that occurs only in a phase** leaves the condition that its coefficient is zero:
`s` occurs in `exp (2πisℓ)` and in the damping by the quadratic form `a s² + 2 s β + γ`. -/
theorem tendsto_integral_damped {F : ℝ × E → ℂ} (hF : Continuous F) {g : E → ℝ}
    (hg : Integrable g μ) (hle : ∀ p, ‖F p‖ ≤ g p.2) {a : ℝ} (ha : 0 < a) {β γ : ℝ × E → ℝ}
    (hβ : Continuous β) (hγ : Continuous γ) (hq : ∀ p, β p ^ 2 ≤ a * γ p)
    (hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (fun p : ℝ × ℝ × E =>
      exp (2 * π * I * p.2.1 * p.1) * F p.2 *
        (Real.exp (-ε * (a * p.1 ^ 2 + 2 * p.1 * β p.2 + γ p.2)) : ℝ))
      (volume.prod (volume.prod μ))) :
    Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ × E, exp (2 * π * I * p.2.1 * p.1) * F p.2 *
        (Real.exp (-ε * (a * p.1 ^ 2 + 2 * p.1 * β p.2 + γ p.2)) : ℝ)
        ∂(volume.prod (volume.prod μ)))
      (𝓝[>] 0) (𝓝 (∫ z, F (0, z) ∂μ)) := by
  -- the factor left after the integral over `s`
  set H : ℝ → ℝ × E → ℂ := fun ε p => F p * exp (-(2 * π * I * p.1 * (β p / a : ℝ))) *
    (Real.exp (-ε * (γ p - β p ^ 2 / a)) : ℝ) with hH
  have hHc : ∀ ε, Continuous (H ε) := fun ε => by fun_prop
  have hHle : ∀ ε, 0 < ε → ∀ p, ‖H ε p‖ ≤ g p.2 := fun ε hε p => by
    have h1 : ‖exp (-(2 * π * I * p.1 * (β p / a : ℝ)))‖ = 1 := by
      rw [norm_exp]
      simp
    have h2 : 0 ≤ γ p - β p ^ 2 / a := by
      rw [sub_nonneg, div_le_iff₀' ha]
      exact hq p
    rw [hH, norm_mul, norm_mul, h1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hε.le h2)))).trans (hle p)
  -- the integral over `s`
  have hs : ∀ ε, 0 < ε → ∀ p : ℝ × E, ∫ s : ℝ, exp (2 * π * I * p.1 * s) * F p *
      (Real.exp (-ε * (a * s ^ 2 + 2 * s * β p + γ p)) : ℝ) =
      ((√(π / (a * ε)) * Real.exp (-(π ^ 2 / (a * ε) * p.1 ^ 2)) : ℝ) : ℂ) * H ε p :=
    fun ε hε p => by
    have h1 := QuantumTeichmuller.integral_exp_mul_gaussian (mul_pos ha hε) p.1
    rw [← integral_add_right_eq_self (fun z : ℝ => cexp (2 * π * I * p.1 * z) *
      (Real.exp (-(a * ε * z ^ 2)) : ℝ)) (β p / a)] at h1
    rw [← h1, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have e1 : Real.exp (-ε * (a * s ^ 2 + 2 * s * β p + γ p)) =
        Real.exp (-ε * (γ p - β p ^ 2 / a)) * Real.exp (-(a * ε * (s + β p / a) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have e2 : exp (2 * π * I * p.1 * s) = exp (-(2 * π * I * p.1 * (β p / a : ℝ))) *
        exp (2 * π * I * p.1 * ((s + β p / a : ℝ) : ℂ)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    simp only [hH, e1, e2]
    push_cast
    ring
  set h : ℝ → ℝ → ℂ := fun ε v => ∫ z, H (ε / a) (v, z) ∂μ with hh
  have hm : ∀ ε v, AEStronglyMeasurable (fun z => H ε (v, z)) μ := fun ε v =>
    ((hHc ε).comp (by fun_prop : Continuous fun z : E => (v, z))).aestronglyMeasurable
  have key := tendsto_integral_gaussian_family (h := h) (M := ∫ z, g z ∂μ) (c := ∫ z, F (0, z) ∂μ)
    (fun ε hε => continuous_of_dominated (fun v => hm _ v)
      (fun v => .of_forall fun z => hHle _ (div_pos hε ha) (v, z)) hg
      (.of_forall fun z => (hHc _).comp (by fun_prop : Continuous fun v : ℝ => (v, z))))
    (fun ε hε v => norm_integral_le_of_norm_le hg
      (.of_forall fun z => hHle _ (div_pos hε ha) (v, z)))
    ?_
  · have hsc : Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun ε : ℝ => a * ε).tendsto' 0 0
        (mul_zero a)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun ε hε =>
          mul_pos ha hε⟩
    refine (key.comp hsc).congr' ?_
    filter_upwards [hi, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : 0 < ε := hε0
    rw [Function.comp_apply, integral_prod_symm _ hε]
    have hint := hε.integral_prod_right
    simp only [hs ε hε0] at hint ⊢
    rw [integral_prod _ hint]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [hh]
    rw [mul_div_cancel_left₀ _ ha.ne', integral_const_mul]
  · refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun q => hm _ _) ?_ hg (.of_forall fun z => ?_)
    · filter_upwards [(eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).prod_inl (𝓝 0)]
        with q hq using .of_forall fun z => hHle _ (div_pos hq ha) _
    · have hc : Continuous fun q : ℝ × ℝ => H (q.1 / a) (q.2, z) := by
        simp only [hH]
        fun_prop
      have := (hc.tendsto (0, 0)).mono_left
        (show 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) ≤ 𝓝 (0, 0) by
          rw [nhds_prod_eq]
          exact prod_mono nhdsWithin_le_nhds le_rfl)
      simpa [hH] using this

end FurtherProofs.HTriangulationLimit

end
