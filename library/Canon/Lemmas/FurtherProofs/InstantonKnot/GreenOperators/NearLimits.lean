/-
Operators near an invertible one for near limits and near Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps

/-!
# Operators near an invertible one

If the limits of an operator over a line and the Green operator move a little, then the operator can
move along.

## Main result

* `FurtherProofs.InstantonKnot.eventually_exists_corner_mem_greenOperators`: an invertible
  operator with finitely many further unknowns and equations.
-/

open scoped Topology
open MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {β₀ β₁ : H →L[ℝ] H} {σ : ℝ} {p q : ℕ}
  {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}

/-- **Operators near an invertible one** exist for near Green operators and near limits. -/
theorem eventually_exists_corner_mem_greenOperators (hσ : σ * σ = 1)
    (hS : corner S ∈ greenOperators σ R β₀ β₁) (iS : S.IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : (SquarePaths H →L[ℝ] SquarePaths H) × (H →L[ℝ] H) × (H →L[ℝ] H) in 𝓝 (R, β₀, β₁),
      ∃ T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ),
        corner T ∈ greenOperators σ z.1 z.2.1 z.2.2 ∧ T.IsInvertible ∧ ‖T - S‖ ≤ ε := by
  obtain ⟨b, h₀, h₁, hb⟩ := hS
  obtain ⟨a, ha, h2⟩ := exists_terms (Z := (H →L[ℝ] H) × (H →L[ℝ] H)) hσ continuous_fst
    continuous_snd
  let D (z : (SquarePaths H →L[ℝ] SquarePaths H) × (H →L[ℝ] H) × (H →L[ℝ] H)) :
      SquarePaths H →L[ℝ] SquarePaths H := greenOperator z.1 (b + (a z.2 - a (β₀, β₁)))
  have hD : Continuous D := continuous_const.add (((fibreMul volume 2).continuous.comp
    (continuous_const.add ((ha.comp continuous_snd).sub continuous_const))).clm_comp continuous_fst)
  have h3 := tendsto_moved hD (R, β₀, β₁) S
  filter_upwards [h3.eventually iS.eventually_nhds,
    h3.eventually (Metric.closedBall_mem_nhds S hε)] with z h4 h5
  refine ⟨_, ⟨b + (a z.2 - a (β₀, β₁)), ?_, ?_, ?_⟩, h4, mem_closedBall_iff_norm.1 h5⟩
  · simpa using h₀.add ((h2 z.2).1.sub (h2 (β₀, β₁)).1)
  · simpa using h₁.add ((h2 z.2).2.sub (h2 (β₀, β₁)).2)
  · have h6 : D (R, β₀, β₁) = corner S := by
      simp only [D, sub_self, add_zero, hb]
    rw [corner_moved, h6, add_sub_cancel]

omit [CompleteSpace H] in
/-- The operators `1 + b R` with two limits in isomorphic spaces. -/
theorem greenOperators_subset_carriedClass {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (A : H ≃L[ℝ] H') :
    greenOperators σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁) ⊆
      carriedClass (pathEquiv A) (pathEquiv A) (greenOperators σ R β₀ β₁) := by
  rintro _ ⟨b, h₀, h₁, rfl⟩
  let c : (H' →L[ℝ] H') →L[ℝ] H →L[ℝ] H := (A.arrowCongr A).symm.toContinuousLinearMap
  have h2 (β : H →L[ℝ] H) : c (A.arrowCongr A β) = β := (A.arrowCongr A).symm_apply_apply β
  refine ⟨c.compLeftContinuousBounded ℝ b, ?_, ?_, ?_⟩
  · have h3 := (c.continuous.tendsto _).comp h₀
    rwa [h2] at h3
  · have h3 := (c.continuous.tendsto _).comp h₁
    rwa [h2] at h3
  · rw [← operatorEquiv_greenOperator A (b := c.compLeftContinuousBounded ℝ b) fun t =>
      ((A.arrowCongr A).apply_symm_apply (b t)).symm]
    exact (operatorEquiv A).symm_apply_apply _

end FurtherProofs.InstantonKnot
