/-
The shift along a line, made antisymmetric in its ends.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.ShiftGrowth

/-!
# The antisymmetric shift

The shifts along a line and along the same line in the other direction add up to a bounded number.
Half their difference changes its sign with the direction and grows like the shift itself.

## Main definitions

* `FurtherNotions.FlowSpace.oddShift`

## Main results

* `FurtherNotions.FlowSpace.IsWeights.exists_abs_oddShift_sub_le`: it is near the shift.
* `FurtherNotions.FlowSpace.IsWeights.exists_dist_le_abs_oddShift`,
  `FurtherNotions.FlowSpace.IsWeights.exists_abs_oddShift_le`: it is the distance up to a factor.
* `FurtherNotions.FlowSpace.IsWeights.exists_oddShift_near`: it takes all values, nearly.
-/

open Set Filter Topology
open Metric.FourPoint

/-- Of a point near a line and a point far from it on the line, the second lies on exactly one side
of the first. -/
theorem Metric.FourPoint.cutoff_add_cutoff {X : Type*} [PseudoMetricSpace X] {v : X → X → X → ℝ}
    {δ M R₁ R₂ : ℝ} {g h x y : X} (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hv : IsCutoff v (R₁ + δ) R₂)
    (hR : R₁ + δ < R₂) (hg : product g x y ≤ M) (hh : product h x y ≤ R₁)
    (hgh : M + R₂ + δ < dist g h) : v h g x + v h g y = 1 := by
  have h0 := delta_nonneg hδ g
  have h1 := min_product_le hδ h x g y
  have h2 := min_product_le hδ g x h y
  have h3 := product_add_product g h x
  have h4 := product_add_product g h y
  rw [product_comm h x g] at h1
  rw [product_comm g x h] at h2
  rcases min_le_iff.1 h1 with h1 | h1
  · rw [hv.one _ _ _ (by linarith), hv.zero _ _ _ ?_, add_zero]
    by_contra! h5
    rcases min_le_iff.1 h2 with h2 | h2 <;> linarith
  · rw [hv.one _ _ _ (h1.trans (by linarith)), hv.zero _ _ _ ?_, zero_add]
    by_contra! h5
    rcases min_le_iff.1 h2 with h2 | h2 <;> linarith

namespace FurtherNotions.FlowSpace

variable {G Z : Type*} [Group G] [MetricSpace Z] {ι κ : G → Z} {ψ χ : ℝ → ℝ} {δ R₁ R₂ : ℝ}

omit [Group G] in
theorem lines_subset_endPairs : lines ι κ ⊆ endPairs ι κ :=
  fun _ hq => ⟨hq.1.1, hq.2.1.2, hq.2.2⟩

omit [Group G] in
theorem swap_mem_lines {q : Z × Z} (hq : q ∈ lines ι κ) : q.swap ∈ lines ι κ :=
  ⟨hq.2.1, hq.1, hq.2.2.symm⟩

variable [MulAction G Z]

/-- Half the difference of the shifts along a line in its two directions. -/
noncomputable def oddShift (ι : G → Z) (ψ χ : ℝ → ℝ) (g g' : G) (q : Z × Z) : ℝ :=
  (shift ι ψ χ g g' q - shift ι ψ χ g g' q.swap) / 2

theorem oddShift_swap (g g' : G) (q : Z × Z) :
    oddShift ι ψ χ g g' q.swap = -oddShift ι ψ χ g g' q := by
  rw [oddShift, oddShift, Prod.swap_swap]
  ring

theorem oddShift_comm (g g' : G) (q : Z × Z) :
    oddShift ι ψ χ g' g q = -oddShift ι ψ χ g g' q := by
  rw [oddShift, oddShift, shift_comm, shift_comm g g' q.swap]
  ring

theorem oddShift_mul (hι : ∀ g h, ι (g * h) = g • ι h) (γ g g' : G) (q : Z × Z) :
    oddShift ι ψ χ (γ * g) (γ * g') (γ • q) = oddShift ι ψ χ g g' q := by
  rw [oddShift, shift_mul hι, Prod.smul_swap, shift_mul hι, oddShift]

namespace IsWeights

variable [PseudoMetricSpace G] [ContinuousConstSMul G Z] (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂)

include h𝓌

theorem oddShift_add (g g' g'' : G) {q : Z × Z} (hq : q ∈ lines ι κ) :
    oddShift ι ψ χ g g' q + oddShift ι ψ χ g' g'' q = oddShift ι ψ χ g g'' q := by
  simp only [oddShift, ← h𝓌.shift_add g g' g'' (lines_subset_endPairs hq),
    ← h𝓌.shift_add g g' g'' (lines_subset_endPairs (swap_mem_lines hq))]
  ring

theorem continuousOn_oddShift (g g' : G) :
    ContinuousOn (oddShift ι ψ χ g g') (lines ι κ) :=
  (((h𝓌.continuousOn_shift g g').mono lines_subset_endPairs).sub
    ((h𝓌.continuousOn_shift g g').comp continuous_swap.continuousOn fun _ hq =>
      lines_subset_endPairs (swap_mem_lines hq))).div_const 2

/-- Only boundedly many elements count for the sum of the shifts in the two directions. -/
theorem exists_lt_dist_of_front_ne {ε : ℝ} (hε : 0 < ε) :
    ∃ r, ∀ g h, ∀ q ∈ lines ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ψ (dist (h⁻¹ • q.1) (h⁻¹ • q.2)) ≠ 0 → r < dist g h →
        χ (dist (h⁻¹ • ι g) (h⁻¹ • q.1)) + χ (dist (h⁻¹ • ι g) (h⁻¹ • q.2)) = 1 := by
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le hε
  refine ⟨M + R₂ + δ, fun g h q hq hg hh hgh => ?_⟩
  have := toEnds_neBot (lines_subset_endPairs hq)
  have := h𝓌.continuous_near
  have := h𝓌.continuous_front
  have h1 : Tendsto (fun p : G × G => κ p.1) (toEnds ι κ q) (𝓝 q.1) :=
    (h𝓌.twin.tendsto_left_iff hq.1).1 (tendsto_comap.comp tendsto_fst)
  have h2 : Tendsto (fun p : G × G => κ p.2) (toEnds ι κ q) (𝓝 q.2) :=
    tendsto_comap.comp tendsto_snd
  have h3 : Continuous fun z => χ (dist (h⁻¹ • ι g) (h⁻¹ • z)) := by fun_prop
  refine tendsto_nhds_unique (((h3.tendsto _).comp h1).add ((h3.tendsto _).comp h2))
    (tendsto_const_nhds.congr' ?_)
  have h4 : Tendsto (fun p : G × G => ψ (dist (h⁻¹ • ι p.1) (h⁻¹ • κ p.2))) (toEnds ι κ q)
      (𝓝 (ψ (dist (h⁻¹ • q.1) (h⁻¹ • q.2)))) :=
    (h𝓌.continuous_near.tendsto _).comp (tendsto_dist_inv_smul h q)
  filter_upwards [hM g q hg, h4.eventually_ne hh] with p h5 h6
  exact (cutoff_add_cutoff h𝓌.metric.fourPoint h𝓌.front h𝓌.lt_front h5
    (not_lt.1 fun h7 => h6 (h𝓌.near.zero _ _ _ h7.le)) hgh).symm

/-- **The antisymmetric shift is near the shift.** -/
theorem exists_abs_oddShift_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ g g', ∀ q ∈ lines ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ε ≤ dist (g'⁻¹ • q.1) (g'⁻¹ • q.2) →
        |oddShift ι ψ χ g g' q - shift ι ψ χ g g' q| ≤ C := by
  classical
  obtain ⟨r, hr⟩ := h𝓌.exists_lt_dist_of_front_ne hε
  obtain ⟨N, hN⟩ := h𝓌.metric.exists_card_le r
  refine ⟨2 * N, fun g g' q hq hg hg' => ?_⟩
  obtain ⟨F, hF, hgF⟩ := hN g
  obtain ⟨F', hF', hgF'⟩ := hN g'
  have h1 : shift ι ψ χ g g' q + shift ι ψ χ g g' q.swap =
      ∑ h ∈ F ∪ F', (shiftTerm ι ψ χ g g' q h + shiftTerm ι ψ χ g g' q.swap h) := by
    rw [shift, shift, ← finsum_add_distrib (h𝓌.finite_support g g' (lines_subset_endPairs hq))
      (h𝓌.finite_support g g' (lines_subset_endPairs (swap_mem_lines hq)))]
    refine finsum_eq_sum_of_support_subset _ fun h hh => ?_
    by_contra hhF
    rw [Finset.coe_union, mem_union, not_or] at hhF
    refine hh ?_
    simp only [shiftTerm, Prod.fst_swap, Prod.snd_swap, dist_comm (h⁻¹ • q.2) (h⁻¹ • q.1)]
    by_cases h2 : ψ (dist (h⁻¹ • q.1) (h⁻¹ • q.2)) = 0
    · simp [h2]
    have h3 := hr g h q hq hg h2 (not_le.1 fun h' => hhF.1 (hgF h h'))
    have h4 := hr g' h q hq hg' h2 (not_le.1 fun h' => hhF.2 (hgF' h h'))
    rw [← mul_add]
    exact mul_eq_zero_of_right _ (by linarith)
  have h2 : |shift ι ψ χ g g' q + shift ι ψ χ g g' q.swap| ≤ 4 * N := by
    have h2 : ∀ h ∈ F ∪ F', |shiftTerm ι ψ χ g g' q h + shiftTerm ι ψ χ g g' q.swap h| ≤ 2 :=
      fun h _ => (abs_add_le _ _).trans ((add_le_add (h𝓌.abs_shiftTerm_le g g' h q)
        (h𝓌.abs_shiftTerm_le g g' h q.swap)).trans_eq one_add_one_eq_two)
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 h2).trans ?_)
    have h3 : ((F ∪ F').card : ℝ) ≤ N + N := by
      exact_mod_cast (Finset.card_union_le F F').trans (add_le_add hF hF')
    rw [nsmul_eq_mul]
    linarith
  have h2 := abs_le.1 h2
  exact abs_le.2 ⟨by rw [oddShift]; linarith, by rw [oddShift]; linarith⟩

/-- The antisymmetric shift between elements near a line is their distance, up to a constant. -/
theorem exists_dist_le_abs_oddShift {ε : ℝ} (hε : 0 < ε) :
    ∃ β, ∀ g g', ∀ q ∈ lines ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ε ≤ dist (g'⁻¹ • q.1) (g'⁻¹ • q.2) → dist g g' ≤ |oddShift ι ψ χ g g' q| + β := by
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_shift hε
  obtain ⟨C, hC⟩ := h𝓌.exists_abs_oddShift_sub_le hε
  refine ⟨β + C, fun g g' q hq hg hg' => ?_⟩
  linarith [hβ g g' q (lines_subset_endPairs hq) hg hg', hC g g' q hq hg hg',
    abs_sub_abs_le_abs_sub (shift ι ψ χ g g' q) (oddShift ι ψ χ g g' q),
    abs_sub_comm (shift ι ψ χ g g' q) (oddShift ι ψ χ g g' q)]

/-- The antisymmetric shift between elements near a line is at most a multiple of their distance,
up to a constant. -/
theorem exists_abs_oddShift_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N C, ∀ g g', ∀ q ∈ lines ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ε ≤ dist (g'⁻¹ • q.1) (g'⁻¹ • q.2) → |oddShift ι ψ χ g g' q| ≤ N * dist g g' + C := by
  obtain ⟨N, hN⟩ := h𝓌.exists_abs_shift_le_mul hε
  obtain ⟨C, hC⟩ := h𝓌.exists_abs_oddShift_sub_le hε
  refine ⟨N, C, fun g g' q hq hg hg' => ?_⟩
  linarith [hN g g' q (lines_subset_endPairs hq) hg hg', hC g g' q hq hg hg',
    abs_sub_abs_le_abs_sub (oddShift ι ψ χ g g' q) (shift ι ψ χ g g' q)]

/-- Every real number is near the antisymmetric shift of an element near the line. -/
theorem exists_oddShift_near :
    ∃ ε > 0, ∃ T, ∀ q ∈ lines ι κ, ∀ s : ℝ,
      ∃ g, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) ∧ |oddShift ι ψ χ 1 g q - s| ≤ T := by
  obtain ⟨ε, hε, T, hT⟩ := h𝓌.exists_shift_near
  obtain ⟨C, hC⟩ := h𝓌.exists_abs_oddShift_sub_le hε
  refine ⟨ε, hε, T + C, fun q hq s => ?_⟩
  have hq' := lines_subset_endPairs hq
  obtain ⟨g₀, h₀, -⟩ := hT q hq' hq.1.2 hq.2.1.1 0
  obtain ⟨g, hg, h⟩ := hT q hq' hq.1.2 hq.2.1.1
    (shift ι ψ χ 1 g₀ q + (s - oddShift ι ψ χ 1 g₀ q))
  refine ⟨g, hg, ?_⟩
  have h1 := abs_le.1 (hC g₀ g q hq h₀ hg)
  have h2 := abs_le.1 h
  exact abs_le.2 ⟨by linarith [h𝓌.shift_add 1 g₀ g hq', h𝓌.oddShift_add 1 g₀ g hq],
    by linarith [h𝓌.shift_add 1 g₀ g hq', h𝓌.oddShift_add 1 g₀ g hq]⟩

end IsWeights

end FurtherNotions.FlowSpace
