/-
A kernel that concentrates at one height.
-/
import Canon.Lemmas.Analysis.GaussLinking.PlaneIntegral

/-!
# A kernel that concentrates at one height

If the heights of a link are multiplied by a large number `l`, the linking integral of Gauss is
carried by the pairs of points of almost equal heights. The kernel behind this is
`l / √(N + (l x)²)³`, with the square `N` of the horizontal distance of two points and the
difference `x` of their heights: for `l → ∞` it tends to the point mass `2 / N` at `x = 0`.

## Main results

* `Kontsevich.Pushoff.tendsto_integral_stretchKernel`: the limit of the integral of a function
  against the kernel over an interval of heights.
* `Kontsevich.Pushoff.norm_integral_stretchKernel_le`: a bound that does not depend on `l`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Pushoff

/-- The kernel `l / √(N + (l x)²)³` of two points at the horizontal distance `√N` whose heights
differ by `x`, after multiplication of the heights by `l`. -/
def stretchKernel (l N x : ℝ) : ℝ := l / Real.sqrt (N + (l * x) ^ 2) ^ 3

variable {a b τ δ C : ℝ} {N : ℝ → ℝ} {A : ℝ → ℂ}

/-- The majorant `x ↦ 1 / √(x² / 2 + δ / 2)³` is integrable. -/
theorem integrable_stretchBound (hδ : 0 < δ) :
    Integrable fun x : ℝ => 1 / Real.sqrt (1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2) ^ 3 :=
  GaussLinking.integrable_inv_sqrt_quadratic_cube (by norm_num) (by linarith)

/-- The integral against the kernel after the substitution `t = τ + x / l`. -/
theorem integral_stretchKernel_eq {l : ℝ} (hl : 0 < l) :
    ∫ t in Ioo a b, stretchKernel l (N t) (t - τ) • A t =
      ∫ x : ℝ, indicator {x | τ + l⁻¹ * x ∈ Ioo a b}
        (fun x => (1 / Real.sqrt (N (τ + l⁻¹ * x) + x ^ 2) ^ 3) • A (τ + l⁻¹ * x)) x := by
  set F : ℝ → ℂ := indicator (Ioo a b) fun t => stretchKernel l (N t) (t - τ) • A t with hF
  have h1 : ∀ x : ℝ, indicator {x | τ + l⁻¹ * x ∈ Ioo a b}
      (fun x => (1 / Real.sqrt (N (τ + l⁻¹ * x) + x ^ 2) ^ 3) • A (τ + l⁻¹ * x)) x =
      (fun y => l⁻¹ • F (τ + y)) (l⁻¹ * x) := by
    intro x
    by_cases hx : τ + l⁻¹ * x ∈ Ioo a b
    · rw [indicator_of_mem (by exact hx)]
      simp only [hF, indicator_of_mem hx, stretchKernel, add_sub_cancel_left, smul_smul]
      rw [mul_inv_cancel_left₀ hl.ne', ← mul_div_assoc, inv_mul_cancel₀ hl.ne']
    · rw [indicator_of_notMem (by exact hx)]
      simp only [hF, indicator_of_notMem hx, smul_zero]
  rw [← integral_indicator measurableSet_Ioo, integral_congr_ae (Eventually.of_forall h1),
    Measure.integral_comp_mul_left (fun y => l⁻¹ • F (τ + y)) l⁻¹, inv_inv, abs_of_pos hl,
    integral_smul, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, integral_add_left_eq_self F τ]

/-- The integrand after the substitution is bounded by an integrable function that does not depend
on `l`. -/
theorem norm_stretched_le (hδ : 0 < δ) (hN : ∀ t ∈ Ioo a b, 0 ≤ N t)
    (hNδ : ∀ t ∈ Ioo a b, δ ≤ N t + (t - τ) ^ 2) (hC : ∀ t ∈ Ioo a b, ‖A t‖ ≤ C) (hC0 : 0 ≤ C)
    {l : ℝ} (hl : 1 ≤ l) (x : ℝ) :
    ‖indicator {x | τ + l⁻¹ * x ∈ Ioo a b}
      (fun x => (1 / Real.sqrt (N (τ + l⁻¹ * x) + x ^ 2) ^ 3) • A (τ + l⁻¹ * x)) x‖ ≤
      1 / Real.sqrt (1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2) ^ 3 * C := by
  by_cases hx : τ + l⁻¹ * x ∈ Ioo a b
  · rw [indicator_of_mem (by exact hx), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (hC _ hx) (norm_nonneg _) (by positivity)
    have h1 := hN _ hx
    have h2 := hNδ _ hx
    have h3 : (l⁻¹ * x) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg x)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl))
    rw [add_sub_cancel_left] at h2
    have h4 : 1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2 ≤ N (τ + l⁻¹ * x) + x ^ 2 := by
      nlinarith [sq_nonneg x]
    have h5 : 0 < 1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2 := by nlinarith [sq_nonneg x]
    exact one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.2 h5) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h4) 3)
  · rw [indicator_of_notMem (by exact hx), norm_zero]
    positivity

/-- **A bound for the integral against the kernel** that does not depend on `l ≥ 1`. -/
theorem norm_integral_stretchKernel_le (hδ : 0 < δ) (hN : ∀ t ∈ Ioo a b, 0 ≤ N t)
    (hNδ : ∀ t ∈ Ioo a b, δ ≤ N t + (t - τ) ^ 2) (hC : ∀ t ∈ Ioo a b, ‖A t‖ ≤ C) (hC0 : 0 ≤ C)
    {l : ℝ} (hl : 1 ≤ l) :
    ‖∫ t in Ioo a b, stretchKernel l (N t) (t - τ) • A t‖ ≤
      (∫ x : ℝ, 1 / Real.sqrt (1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2) ^ 3) * C := by
  rw [integral_stretchKernel_eq (zero_lt_one.trans_le hl), ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_stretchBound hδ).mul_const C)
    (Eventually.of_forall fun x => norm_stretched_le hδ hN hNδ hC hC0 hl x)

/-- **The kernel concentrates at the height `τ`**: the limit of the integral of a function against
it, over an interval of heights that does not end at `τ`. -/
theorem tendsto_integral_stretchKernel [Decidable (τ ∈ Ioo a b)] (hδ : 0 < δ)
    (hN : ∀ t ∈ Ioo a b, 0 ≤ N t) (hNδ : ∀ t ∈ Ioo a b, δ ≤ N t + (t - τ) ^ 2)
    (hC : ∀ t ∈ Ioo a b, ‖A t‖ ≤ C) (hcN : ContinuousOn N (Ioo a b))
    (hcA : ContinuousOn A (Ioo a b)) (ha : τ ≠ a) (hb : τ ≠ b) :
    Tendsto (fun l => ∫ t in Ioo a b, stretchKernel l (N t) (t - τ) • A t) atTop
      (𝓝 (if τ ∈ Ioo a b then (2 / N τ) • A τ else 0)) := by
  have hC' : ∀ t ∈ Ioo a b, ‖A t‖ ≤ |C| := fun t ht => (hC t ht).trans (le_abs_self C)
  have hlim : ∀ x : ℝ, Tendsto (fun l : ℝ => τ + l⁻¹ * x) atTop (𝓝 τ) := fun x => by
    simpa using (tendsto_inv_atTop_zero.mul_const x).const_add τ
  have hval : (if τ ∈ Ioo a b then (2 / N τ) • A τ else 0) =
      ∫ x : ℝ, if τ ∈ Ioo a b then (1 / Real.sqrt (N τ + x ^ 2) ^ 3) • A τ else 0 := by
    split_ifs with h
    · have h0 : 0 < N τ := by simpa using hδ.trans_le (hNδ τ h)
      have h1 := GaussLinking.integral_inv_sqrt_quadratic_cube (A := 1) (B := 0) (E := N τ)
        zero_lt_one (by linarith)
      simp only [one_mul, mul_zero, zero_mul, add_zero, Real.sqrt_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_comm _ (N τ)] at h1
      rw [integral_smul_const, h1]
    · rw [integral_zero]
  rw [hval]
  refine Tendsto.congr' (f₁ := fun l : ℝ => ∫ x : ℝ, indicator {x | τ + l⁻¹ * x ∈ Ioo a b}
      (fun x => (1 / Real.sqrt (N (τ + l⁻¹ * x) + x ^ 2) ^ 3) • A (τ + l⁻¹ * x)) x) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with l hl
    exact (integral_stretchKernel_eq hl).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 1 / Real.sqrt (1 / 2 * x ^ 2 + 2 * 0 * x + δ / 2) ^ 3 * |C|) ?_ ?_
    ((integrable_stretchBound hδ).mul_const _) ?_
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hc : Continuous fun x : ℝ => τ + l⁻¹ * x := by fun_prop
    have hs : MeasurableSet {x | τ + l⁻¹ * x ∈ Ioo a b} := measurableSet_Ioo.preimage hc.measurable
    rw [aestronglyMeasurable_indicator_iff hs]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (ContinuousOn.div continuousOn_const
      (ContinuousOn.pow (ContinuousOn.sqrt ((hcN.comp hc.continuousOn fun x hx => hx).add
        (by fun_prop))) 3) fun x hx => ?_) (hcA.comp hc.continuousOn fun x hx => hx)) hs
    have h1 := hN _ hx
    have h2 := hNδ _ hx
    rw [add_sub_cancel_left, mul_pow] at h2
    have h3 : 0 < N (τ + l⁻¹ * x) + x ^ 2 := by
      by_contra h
      have h4 : x ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg x)
      rw [h4] at h2 h
      linarith
    exact (pow_pos (Real.sqrt_pos.2 h3) 3).ne'
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact Eventually.of_forall fun x => norm_stretched_le hδ hN hNδ hC' (abs_nonneg C) hl x
  · refine Eventually.of_forall fun x => ?_
    by_cases h : τ ∈ Ioo a b
    · simp only [if_pos h]
      have hmem : ∀ᶠ l : ℝ in atTop, τ + l⁻¹ * x ∈ Ioo a b :=
        (hlim x).eventually (Ioo_mem_nhds h.1 h.2)
      have h0 : 0 < N τ := by simpa using hδ.trans_le (hNδ τ h)
      have hN1 : Tendsto (fun l : ℝ => N (τ + l⁻¹ * x)) atTop (𝓝 (N τ)) :=
        (hcN.continuousAt (Ioo_mem_nhds h.1 h.2)).tendsto.comp (hlim x)
      have hA1 : Tendsto (fun l : ℝ => A (τ + l⁻¹ * x)) atTop (𝓝 (A τ)) :=
        (hcA.continuousAt (Ioo_mem_nhds h.1 h.2)).tendsto.comp (hlim x)
      have hk : Tendsto (fun l : ℝ => (1 / Real.sqrt (N (τ + l⁻¹ * x) + x ^ 2) ^ 3) •
          A (τ + l⁻¹ * x)) atTop (𝓝 ((1 / Real.sqrt (N τ + x ^ 2) ^ 3) • A τ)) :=
        ((tendsto_const_nhds.div ((hN1.add_const _).sqrt.pow 3)
          (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne').smul hA1)
      refine hk.congr' ?_
      filter_upwards [hmem] with l hl
      rw [indicator_of_mem (by exact hl)]
    · simp only [if_neg h]
      have hmem : ∀ᶠ l : ℝ in atTop, τ + l⁻¹ * x ∉ Ioo a b := by
        have h1 : τ < a ∨ b < τ := by
          by_contra! hcon
          exact h ⟨lt_of_le_of_ne hcon.1 ha.symm, lt_of_le_of_ne hcon.2 hb⟩
        rcases h1 with h1 | h1
        · filter_upwards [(hlim x).eventually (gt_mem_nhds h1)] with l hl hx
          exact lt_asymm hl hx.1
        · filter_upwards [(hlim x).eventually (lt_mem_nhds h1)] with l hl hx
          exact lt_asymm hl hx.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem] with l hl
      rw [indicator_of_notMem (by exact hl)]

end Pushoff

end Kontsevich

end
