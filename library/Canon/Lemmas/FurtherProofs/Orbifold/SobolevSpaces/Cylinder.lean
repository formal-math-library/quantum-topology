/-
Sections over the cylinder on a closed bifold and their null sets in the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartMeasure
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian

/-!
# Sections over the cylinder on a bifold and in the charts

A path of pairs of forms in the charts of a bifold gives, after a weight, a section over the
cylinder.  The charts carry null sets to null sets and back.

## Main definitions

* `FurtherProofs.Orbifold.Official.PairJets`, `FurtherProofs.Orbifold.Official.PairValues`: the
  Banach spaces over the cylinder.
* `FurtherProofs.Orbifold.Official.weightedPair`: the section of a path.

## Main results

* `FurtherProofs.Orbifold.Official.ae_chart`, `FurtherProofs.Orbifold.Official.ae_lift`: null
  sets in the charts.
-/

open scoped Manifold ContDiff
open Set MeasureTheory MeasureTheory.Measure InstantonWeb GaugeAnalysis.ConvexCharts
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section NullSets

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- Null sets in the charts are null sets in the manifold over the bifold. -/
private theorem ae_over {R : charts A → ℝ × Coord n → Prop} (h : ∀ i, ∀ᵐ p, R i p) :
    ∀ᵐ q ∂(overFrame g hA).cylinder.volume, R (Over.index q.2) (q.1, Over.coord q.2) := by
  have h1 (i : charts A) : ∀ᵐ q ∂(overFrame g hA).cylinder.volume,
      q.2 ∈ (overAtlas A).chart i '' (overAtlas A).domain i →
        R i (q.1, inv (overAtlas A) i q.2) :=
    InstantonKnot.Official.ae_of_chart (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (h i) i
  filter_upwards [ae_all_iff.2 h1] with q hq
  have h2 := inv_chart (A := overAtlas A) (i := q.2.index) (fun x hx y hy h =>
    (Over.coord_mk hx).symm.trans ((congrArg Over.coord h).trans (Over.coord_mk hy))) q.2.coord_mem
  have h3 : (overAtlas A).chart q.2.index q.2.coord = q.2 := Over.mk_coord _
  rw [h3] at h2
  exact h2 ▸ hq q.2.index ⟨_, q.2.coord_mem, h3⟩

/-- The volume of the manifold over the bifold. -/
private theorem volume_cover : (metricFrame g ho hA).cover.volume = (overFrame g hA).volume := by
  have h : (InvariantMetric.carried (isIsometry_move g ho hA)).volume = (overFrame g hA).volume :=
    InstantonKnot.MetricFrame.volume_regauge ..
  exact h

variable [MeasurableSpace M] [BorelSpace M]

/-- What holds almost everywhere over the charts holds almost everywhere over the cylinder. -/
theorem ae_lift {R : charts A → ℝ × Coord n → Prop} (h : ∀ i, ∀ᵐ p, R i p) :
    ∀ᵐ q ∂(metricFrame g ho hA).cylinder.volume,
      R (Over.index (lift q.2)) (q.1, Over.coord (lift q.2)) := by
  have h2 := ae_over g hA h
  rw [InstantonKnot.MetricFrame.volume_cylinder, ← volume_cover g ho hA] at h2
  rw [MetricFrame.volume_cylinder]
  exact (QuasiMeasurePreserving.prodMap (.id volume)
    (metricFrame g ho hA).quasiMeasurePreserving_lift).ae h2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- What holds almost everywhere over the cylinder holds almost everywhere over a chart. -/
theorem ae_chart {Q : ℝ × Bifold A → Prop} (h : ∀ᵐ q ∂(metricFrame g ho hA).cylinder.volume, Q q)
    (i : A.Index) : ∀ᵐ p : ℝ × Coord n, p.2 ∈ A.domain i → Q (p.1, A.chart i p.2) := by
  let f : Coord n → Bifold A := A.chart i
  have hD := (A.isOpen_domain i).measurableSet
  have hc : ContinuousOn f (A.domain i) := A.continuousOn_chart i
  obtain ⟨f', hf', hf⟩ := hc.aemeasurable hD (μ := volume)
  have h1 : QuasiMeasurePreserving f' (volume.restrict (A.domain i)) (metricFrame g ho hA).volume :=
    ⟨hf', AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.map_apply hf' hs]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_comp_chart (I := I) g ho hA (measure_eq_zero_iff_ae_notMem.1 h0) i, hf]
        with x h2 (h3 : f x = f' x) h4
      exact h2 ((congrArg (· ∈ s) h3).mpr h4)⟩
  rw [MetricFrame.volume_cylinder] at h
  have h2 := (QuasiMeasurePreserving.prodMap (.id volume) h1).ae h
  have h3 : (volume : Measure ℝ).prod (volume.restrict (A.domain i)) =
      volume.restrict (univ ×ˢ A.domain i) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h4 := quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)).ae hf
  rw [h3] at h2 h4
  filter_upwards [(ae_restrict_iff' (MeasurableSet.univ.prod hD)).1 (h2.and h4)] with p hp hpi
  obtain ⟨h6, h7⟩ := hp ⟨mem_univ _, hpi⟩
  exact (congrArg (fun y => Q (p.1, y)) h7).mpr h6

end NullSets

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The section over the cylinder, after the weight `exp (ε t)`, that a path of pairs gives. -/
def weightedPair (ε : ℝ) (v : ℝ → FramePair A) (q : ℝ × Bifold A) :
    pairsIn imaginary (valuesIn 3 imaginary) :=
  Real.exp (ε * q.1) • toPair g hA (v q.1) q.2

/-- The function of a multiple of a pair. -/
theorem toPair_smul (c : ℝ) (u : FramePair A) (p : Bifold A) :
    toPair g hA (c • u) p = c • toPair g hA u p :=
  Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_smul c u.1) p) (congrFun (toForm_smul g hA c u.2) p)

variable [MeasurableSpace M] [BorelSpace M]

/-- The one-jets over the cylinder of class `L²`. -/
abbrev PairJets : Type _ := (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets

/-- The sections over the cylinder of class `L²`. -/
abbrev PairValues : Type _ :=
  Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 (metricFrame g ho hA).cylinder.volume

end FurtherProofs.Orbifold.Official
