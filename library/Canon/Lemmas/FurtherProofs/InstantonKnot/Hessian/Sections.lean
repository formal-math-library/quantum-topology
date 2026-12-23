/-
The smooth sections of a metric bundle over a closed manifold in the charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Manifold.RefinedIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Sections of a metric bundle in the charts

The preferred charts of a manifold with a `FurtherProofs.InstantonKnot.MetricFrame` are made
smaller, such that each lies in a gauge.  Over such a chart a section of a bundle is a function
with values in the fibre, by the turn of the gauge, and the volume has a smooth density.  So the
smooth sections over a closed manifold have the readings of `DiracSystem.SectionCharts`, in which
operators of Dirac type are treated.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Base`: the manifold with smaller charts.
* `FurtherProofs.InstantonKnot.MetricBundle.sectionCharts`: the sections over its charts.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace MetricFrame

variable (T : MetricFrame I M n)

/-- The set of the gauge at a point, as a neighbourhood. -/
def nhd (x : M) : TopologicalSpace.OpenNhdsOf x where
  carrier := T.source (T.index x)
  is_open' := T.isOpen_source _
  mem' := T.mem_source_index x

/-- The manifold with charts inside the gauges. -/
abbrev Base : Type _ := Refined H M T.nhd

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of the volume, for the preferred chart at each point. -/
def density (x : M) : ℝ := (chartDensity T.frame x (extChartAt I x x)).toReal

/-- The density of the volume in a chart. -/
theorem chartJac_mul_density (c : M) {x : M} (hx : x ∈ (extChartAt I c).source) :
    chartJac I c x * T.density x = (chartDensity T.frame c (extChartAt I c x)).toReal := by
  rw [← ofReal_abs_det_mul_chartDensity T.frame ⟨hx, mem_extChartAt_source x⟩, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end MetricFrame

namespace MetricBundle

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (F : MetricBundle T V)

/-- The sections over the charts of the manifold. -/
def sectionCharts : DiracSystem.SectionCharts I T.Base (fun _ => V) V where
  fibre _ := ⊤
  coord c x := (F.turn (T.index c) x).toLinearEquiv.toLinearMap
  vector c x := (F.turn (T.index c) x).symm.toLinearEquiv.toLinearMap
  vector_mem _ _ _ _ := Submodule.mem_top
  coord_vector c x _ p := (F.turn (T.index c) x).apply_symm_apply p
  vector_coord c x _ w _ := (F.turn (T.index c) x).symm_apply_apply w
  inner_coord c d x _ _ w _ w' _ :=
    ((F.turn (T.index c) x).inner_map_map w w').trans
      ((F.turn (T.index d) x).inner_map_map w w').symm
  contDiffOn_transition c d f O hO hd hf := by
    have hs : MapsTo (extChartAt I c).symm O
        (T.source (T.index c) ∩ T.source (T.index d)) := fun y hy =>
      ⟨Refined.toBase_symm_mem c (hO hy), ((Refined.extChartAt_source d).subset (hd y hy)).2⟩
    let L : E → V →L[ℝ] V := fun y => ((F.turn (T.index d) ((extChartAt I c).symm y)).symm.trans
      (F.turn (T.index c) ((extChartAt I c).symm y))).toContinuousLinearEquiv.toContinuousLinearMap
    have h : ContDiffOn ℝ ∞ L O := contDiffOn_clm_apply.2 fun p =>
      ((F.contMDiffOn_turn (T.index c) (T.index d) p).comp
        ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M) c).mono fun y hy =>
          Refined.extChartAt_target_subset c (hO hy)) hs).contDiffOn
    exact h.clm_apply hf
  density := T.density
  contDiffOn_density c := ((T.contDiffOn_toReal_chartDensity (Refined.toBase c)).mono
    (Refined.extChartAt_target_subset c)).congr fun y hy => by
      have hy' := Refined.extChartAt_target_subset c hy
      refine (T.chartJac_mul_density (Refined.toBase c)
        ((extChartAt I (Refined.toBase c)).map_target hy')).trans ?_
      rw [(extChartAt I (Refined.toBase c)).right_inv hy']
  density_pos c x hx := by
    have hx' := ((Refined.extChartAt_source c).subset hx).1
    exact (T.toReal_chartDensity_pos (Refined.toBase c)
      ((extChartAt I (Refined.toBase c)).map_source hx')).trans_eq
        (T.chartJac_mul_density (Refined.toBase c) hx').symm

end MetricBundle

end FurtherProofs.InstantonKnot

end
