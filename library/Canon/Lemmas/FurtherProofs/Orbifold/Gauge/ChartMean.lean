/-
Square-integrable sections over an orbifold read in a gauge and in coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ChartMean
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume

/-!
# Square-integrable sections in coordinates

A square-integrable section of a metric bundle, read in a gauge and in coordinates of the manifold
over the orbifold, is a square-integrable function, and it depends linearly and continuously on the
section.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_map_extChartAt_symm_le`: the volume in a chart.
* `FurtherProofs.Orbifold.MetricBundle.exists_readLp`: sections in coordinates.
-/

open scoped ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}

/-- On compact sets the coordinates of a chart carry the volume of the vector space to a multiple of
the Riemannian volume at most. -/
theorem MetricFrame.exists_map_extChartAt_symm_le [I.Boundaryless] (T : MetricFrame I M n)
    (c : Cover I M) {K : Set E} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).target)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, (μ.restrict K).map (proj ∘ (extChartAt I c).symm) ≤ C • T.volume := by
  obtain ⟨C, hC⟩ := T.cover.exists_map_extChartAt_symm_le c hK hKc μ
  have hc : ContinuousOn (extChartAt I c).symm K := (continuousOn_extChartAt_symm c).mono hKc
  have hL := hK.image_of_continuousOn hc
  obtain ⟨D, -, hD⟩ := T.exists_map_restrict_le hL
  have hm := hc.aemeasurable (μ := μ) hK.measurableSet
  refine ⟨C * D, ?_⟩
  have h1 : ∀ᵐ y ∂(μ.restrict K).map (extChartAt I c).symm, y ∈ (extChartAt I c).symm '' K :=
    (ae_map_iff hm hL.measurableSet).2 ((ae_restrict_mem hK.measurableSet).mono fun y hy =>
      mem_image_of_mem _ hy)
  rw [← AEMeasurable.map_map_of_aemeasurable continuous_proj.measurable.aemeasurable hm,
    ← Measure.restrict_eq_self_of_ae_mem h1, mul_smul]
  refine (Measure.map_mono (Measure.restrict_mono le_rfl hC) continuous_proj.measurable).trans ?_
  rw [Measure.restrict_smul, Measure.map_smul]
  exact smul_mono_right C (hD.trans (smul_mono_right _ Measure.restrict_le_self))

/-- **Sections in the mean, read in a gauge and in coordinates.** -/
theorem MetricBundle.exists_readLp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (k : T.cover.Index)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : X → Cover I M} (hψ : AEMeasurable ψ μ)
    {C : ℝ≥0} (h : μ.map (proj ∘ ψ) ≤ C • T.volume) :
    ∃ L : Lp V 2 T.volume →L[ℝ] Lp V 2 μ, ∀ f, L f =ᵐ[μ] fun x =>
      F.cover.read k (f ∘ proj) (ψ x) := by
  let b := stdOrthonormalBasis ℝ V
  let A : Cover I M → V →L[ℝ] V := fun y => (F.cover.turn k y).toContinuousLinearEquiv
  have hA : StronglyMeasurable A := by
    have h1 : A = fun y => ∑ j, ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))
        (F.cover.turn k y (b j)) := funext fun y => ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, b.repr_apply_apply]
      rfl
    rw [h1]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable
        (F.cover.stronglyMeasurable_turn k stronglyMeasurable_const)
  have hA' : MemLp (A ∘ ψ) ∞ μ :=
    memLp_top_of_bound (hA.aestronglyMeasurable.comp_aemeasurable hψ) 1 <|
      ae_of_all _ fun x => (F.cover.turn k (ψ x)).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨L, hL⟩ := PropertyP.Interior.exists_compLp
    (continuous_proj.measurable.comp_aemeasurable hψ) h V (p := 2)
  refine ⟨fieldMulL μ (A ∘ ψ) hA' ∘L L, fun f => (coeFn_fieldMulL hA' (L f)).trans ?_⟩
  filter_upwards [hL f] with x hx
  rw [hx]
  rfl

end FurtherProofs.Orbifold
