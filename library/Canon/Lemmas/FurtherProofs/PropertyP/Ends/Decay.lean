/-
Solutions of elliptic inequalities tend to zero on ends which are invariant under translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Decay on ends with translations

On ends with translations the interior estimates hold with the same constants for all translates of
a compact piece.  So a smooth function `w` in `L⁴`, for which an operator of Dirac type is bounded
by `1 + ‖w‖ + ‖w‖ ^ 2`, tends to zero at infinity.

## Main result

* `FurtherProofs.PropertyP.HasTranslations.tendsto_cocompact_of_memLp`: the decay.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- **Solutions of elliptic inequalities tend to zero** on ends with translations. -/
theorem HasTranslations.tendsto_cocompact_of_memLp (h : HasTranslations e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : Continuous τ) (hc : ∀ r, IsCompact {x | τ x ≤ r})
    (hγ : IsDiracSymbol γ) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hw4 : MemLp w 4 (frameVolume e)) {R B : ℝ} (hB : ∀ x, R ≤ τ x →
      ‖∑ i, γ i (frameDeriv e i w x)‖ ≤ B * (1 + ‖w x‖ + ‖w x‖ ^ 2)) :
    Tendsto w (cocompact M) (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- the interior estimate on a piece of the ends
  obtain ⟨ε, hε, hint⟩ := hγ.exists_norm_le_of_eLpNorm_le he (K := {x | 2 ≤ τ x ∧ τ x ≤ 3})
    (O := {x | 1 < τ x}) ((hc 3).of_isClosed_subset
      ((isClosed_le continuous_const hτ).inter (isClosed_le hτ continuous_const)) fun x hx => hx.2)
    (isOpen_lt continuous_const hτ) (fun x hx => one_lt_two.trans_le hx.1) (abs_nonneg B)
    (half_pos hδ)
  obtain ⟨S, hSw, hSR⟩ := (((tendsto_eLpNorm_indicator_le hτ.measurable (by simp) (by simp)
    hw4).eventually_le_const (ENNReal.coe_pos.2 hε)).and (eventually_ge_atTop (max R 0))).exists
  rw [eventually_iff, mem_cocompact]
  refine ⟨{x | τ x ≤ S + 2}, hc _, fun x hx => ?_⟩
  have hx' : S + 2 < τ x := not_le.1 hx
  have hS0 : 0 ≤ S := (le_max_right _ _).trans hSR
  have hRS : R ≤ S := (le_max_left _ _).trans hSR
  obtain ⟨s, hs⟩ : ∃ s, s = τ x - 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ, hσs, hσt⟩ := h s (by linarith)
  obtain ⟨z, hz, rfl⟩ := hσt x (by linarith)
  have hz2 : τ z = 2 := by
    have := (hσs z hz).2
    linarith
  have hσ1 : {x | 1 < τ x} ⊆ σ.source := fun y hy => (hσs y (zero_lt_one.trans hy)).1
  have hσS : ∀ y, 1 < τ y → S ≤ τ (σ y) := fun y hy => by
    rw [(hσs y (zero_lt_one.trans hy)).2]
    linarith
  have hsmall : eLpNorm (w ∘ σ) 4 (μ.restrict {x | 1 < τ x}) ≤ ε := by
    set k := {x | S ≤ τ x}.indicator w
    have hk : AEStronglyMeasurable k μ :=
      hw.continuous.aestronglyMeasurable.indicator (isClosed_le continuous_const hτ).measurableSet
    have h3 : w ∘ σ =ᵐ[μ.restrict {x | 1 < τ x}] k ∘ σ := by
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const hτ).measurableSet] with y hy
      exact (indicator_of_mem (s := {x | S ≤ τ x}) (hσS y hy) w).symm
    refine ((eLpNorm_congr_ae h3).trans_le
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hσ1 le_rfl)).trans ?_)).trans hSw
    rw [← eLpNorm_map_measure (hσ.map_restrict ▸ hk.restrict) (hσ.aemeasurable μ), hσ.map_restrict]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [mem_ofPred_eq, dist_zero_right]
  refine (hint (w ∘ σ) ((hw.of_le (by simp)).comp_contMDiffOn ((hσ.contMDiffOn.mono hσ1).of_le
    (by simp))) (fun y hy => ?_) hsmall z ⟨hz2.ge, by rw [hz2]; norm_num⟩).trans_lt
      (half_lt_self hδ)
  simp only [hσ.frameDeriv_comp (hσ1 hy) _ (hw.mdifferentiableAt (by simp))]
  exact (hB _ (hRS.trans (hσS y hy))).trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))

end FurtherProofs.PropertyP
