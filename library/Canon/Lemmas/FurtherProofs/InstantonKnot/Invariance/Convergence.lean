/-
Sequences of solutions which converge after gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction

/-!
# Convergence of solutions

Let the fields of a sequence of solutions come close to that of a solution after gauge
transformations.  Then these transformations carry the sequence to one which converges in the space
of solutions.

## Main result

* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.exists_tendsto_smul`
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.InstantonKnot.Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [Zero Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- Transforms which are close to a bounded connection belong to bounded transformations. -/
private theorem exists_edist_le {y z : P.SolutionSpace K} {δ : ℝ≥0∞}
    (hl : edist y.parameter z.parameter ≤ δ)
    (h : ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g y.field) z.field δ) :
    ∃ g : F.boundedGaugeGroup, edist (g • y) z ≤ δ := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨C', hC'⟩ := z.isSolution.isField.2
  have h1 : F.theory.IsField (F.gaugeTransform u y.field) :=
    ⟨y.isSolution.isField.1.gaugeTransform hu, C + C', fun x =>
      (norm_le_norm_sub_add _ (z.field x)).trans (add_le_add (hC x) (hC' x))⟩
  let w : P.SolutionSpace K := ⟨(y.parameter, F.gaugeTransform u y.field),
    IsInvariant.mem_solutions y.2 h1 ⟨u, hu, rfl⟩⟩
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff (z := y) (w := w)).2 ⟨rfl, u, hu, rfl⟩
  refine ⟨g, hg ▸ (edist_eq _ _).trans_le (max_le hl (max_le ?_ ?_))⟩
  · exact h.eLpNorm_le 2 (by simp)
  · exact h.eLpNorm_le 4 (by simp)

/-- **A sequence of solutions converges after gauge transformations** if its fields come close to
the limit. -/
theorem exists_tendsto_smul {y : ℕ → P.SolutionSpace K} {z : P.SolutionSpace K}
    (hl : Tendsto (fun n => (y n).parameter) atTop (𝓝 z.parameter))
    (h : ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (y n).field) z.field δ) :
    ∃ g : ℕ → F.boundedGaugeGroup, Tendsto (fun n => g n • y n) atTop (𝓝 z) := by
  let d (n : ℕ) : ℝ≥0∞ := ⨅ g : F.boundedGaugeGroup, edist (g • y n) z
  have h1 (n : ℕ) : ∃ g : F.boundedGaugeGroup, edist (g • y n) z ≤ d n + (n : ℝ≥0∞)⁻¹ := by
    by_cases hn : d n = ⊤
    · exact ⟨1, by rw [hn, top_add]; exact le_top⟩
    · obtain ⟨g, hg⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hn
        (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
      exact ⟨g, hg.le⟩
  choose g hg using h1
  have h2 : Tendsto d atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun δ hδ => by
    filter_upwards [h δ hδ, EMetric.tendsto_nhds.1 hl δ hδ] with n hn hn'
    obtain ⟨g, hg⟩ := exists_edist_le hn'.le hn
    exact (iInf_le _ g).trans hg
  refine ⟨g, tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun n => zero_le) hg)⟩
  have h3 := h2.add ENNReal.tendsto_inv_nat_nhds_zero
  rwa [add_zero] at h3

end FurtherProofs.InstantonKnot.Problem.SolutionSpace
