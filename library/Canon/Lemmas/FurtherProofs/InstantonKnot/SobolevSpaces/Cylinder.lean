/-
Sections over the cylinder on a closed three-manifold and their null sets in the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Sections over the cylinder and in the charts

A path of pairs of forms in the charts gives, after a weight, a section over the cylinder.  The
charts carry the null sets of the cylinder to null sets and back.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.PairJets`,
  `FurtherProofs.InstantonKnot.Official.PairValues`: the Banach spaces over the cylinder.
* `FurtherProofs.InstantonKnot.Official.weightedPair`: the section of a path.

## Main results

* `FurtherProofs.InstantonKnot.Official.ae_chart`,
  `FurtherProofs.InstantonKnot.Official.ae_of_chart`: null sets in the charts.
-/

open scoped Manifold ContDiff Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open MeasureTheory MeasureTheory.Measure Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section NullSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {n : ℕ}
  {A : BifoldAtlas n I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- A chart carries null sets to null sets and back. -/
private theorem exists_quasiMeasurePreserving_chart (i : A.Index) :
    ∃ (f : Coord n → M) (f' : M → Coord n),
      QuasiMeasurePreserving f (volume.restrict (A.domain i))
        (frameCover (I := I) g ho hA).toMetricFrame.volume ∧
      QuasiMeasurePreserving f'
        ((frameCover (I := I) g ho hA).toMetricFrame.volume.restrict (A.chart i '' A.domain i))
          volume ∧
      (∀ᵐ x ∂volume.restrict (A.domain i), f x = A.chart i x) ∧
      ∀ᵐ p ∂(frameCover (I := I) g ho hA).toMetricFrame.volume.restrict (A.chart i '' A.domain i),
        f' p = inv A i p := by
  set D := A.domain i
  set V := (frameCover (I := I) g ho hA).toMetricFrame.volume
  set ρ := (volume.restrict D).withDensity fun x => ENNReal.ofReal √(g.gram i x).det
  have hD : MeasurableSet D := (A.isOpen_domain i).measurableSet
  have hO : IsOpen (A.chart i '' D) := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  obtain ⟨f, hf, hfe⟩ : AEMeasurable (A.chart i) (volume.restrict D) :=
    ContinuousOn.aemeasurable (fun x hx => (A.contMDiffAt_chart i x hx
      (isFree_of_mem_domain hx)).continuousAt.continuousWithinAt) hD
  obtain ⟨f', hf', hfe'⟩ : AEMeasurable (inv A i) (V.restrict (A.chart i '' D)) :=
    ContinuousOn.aemeasurable (wholeSection (I := I) (hA i)).contMDiffOn_toFun.continuousOn
      hO.measurableSet
  have hc : ContinuousOn (g.gram i) D := continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
    (g.contDiffOn_gram i μ ν).continuousOn
  have h1 : volume.restrict D ≪ ρ := withDensity_absolutelyContinuous'
    ((ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
      continuous_id.matrix_det)).comp_continuousOn hc |>.aemeasurable hD) <| by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos)).ne'
  have h2 : ρ ≪ volume.restrict D := withDensity_absolutelyContinuous _ _
  have h3 : ρ.map f = V.restrict (A.chart i '' D) :=
    (Measure.map_congr (h2.ae_le hfe.symm)).trans (map_withDensity_chart g ho hA i)
  refine ⟨f, f', ⟨hf, (h1.map hf).trans ?_⟩, ⟨hf', ?_⟩, hfe.symm, hfe'.symm⟩
  · rw [h3]
    exact absolutelyContinuous_of_le Measure.restrict_le_self
  · have h4 : f' ∘ f =ᵐ[ρ] id := by
      have h5 : ∀ᵐ x ∂ρ, f' (f x) = inv A i (f x) :=
        ae_of_ae_map hf.aemeasurable (h3 ▸ hfe'.symm)
      filter_upwards [h5, h2.ae_le hfe, h2.ae_le (ae_restrict_mem hD)] with x h6 h7 h8
      rw [Function.comp_apply, h6, ← h7]
      exact inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) h8
    rw [← h3, Measure.map_map hf' hf, Measure.map_congr h4, Measure.map_id]
    exact h2.trans (absolutelyContinuous_of_le Measure.restrict_le_self)

variable [SecondCountableTopology M]

/-- What holds almost everywhere over the cylinder holds almost everywhere over a chart. -/
theorem ae_chart {Q : ℝ × M → Prop}
    (h : ∀ᵐ q ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume, Q q) (i : A.Index) :
    ∀ᵐ p : ℝ × Coord n, p.2 ∈ A.domain i → Q (p.1, A.chart i p.2) := by
  obtain ⟨f, -, hf, -, h1, -⟩ := exists_quasiMeasurePreserving_chart (I := I) g ho hA i
  rw [MetricFrame.volume_cylinder] at h
  have h2 := (QuasiMeasurePreserving.prodMap (.id volume) hf).ae h
  have h3 : (volume : Measure ℝ).prod (volume.restrict (A.domain i)) =
      volume.restrict (univ ×ˢ A.domain i) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h4 := quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)).ae h1
  rw [h3] at h2 h4
  have h5 := (ae_restrict_iff' (MeasurableSet.univ.prod (A.isOpen_domain i).measurableSet)).1
    (h2.and h4)
  filter_upwards [h5] with p hp hpi
  obtain ⟨h6, h7⟩ := hp ⟨mem_univ _, hpi⟩
  rw [← h7]
  exact h6

/-- What holds almost everywhere over the charts holds almost everywhere over the cylinder. -/
theorem ae_of_chart {R : ℝ × Coord n → Prop} (h : ∀ᵐ p, R p) (i : A.Index) :
    ∀ᵐ q ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume,
      q.2 ∈ A.chart i '' A.domain i → R (q.1, inv A i q.2) := by
  obtain ⟨-, f, -, hf, -, h1⟩ := exists_quasiMeasurePreserving_chart (I := I) g ho hA i
  have hO := (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).measurableSet
  have h2 := (QuasiMeasurePreserving.prodMap (.id volume) hf).ae h
  have h4 := quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)).ae h1
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
    ← MetricFrame.volume_cylinder] at h2 h4
  filter_upwards [(ae_restrict_iff' (MeasurableSet.univ.prod hO)).1 (h2.and h4)] with q hq hqi
  obtain ⟨h6, h7⟩ := hq ⟨mem_univ _, hqi⟩
  rw [← h7]
  exact h6

end NullSets

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [CompactSpace M]

/-- The manifold carries the Borel sets. -/
local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The one-jets over the cylinder of class `L²`. -/
abbrev PairJets : Type _ := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jets

/-- The sections over the cylinder of class `L²`. -/
abbrev PairValues : Type _ := Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2
  (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume

/-- The section over the cylinder, after the weight `exp (ε t)`, that a path of pairs gives. -/
def weightedPair (ε : ℝ) (v : ℝ → FramePair A) (q : ℝ × M) :
    pairsIn imaginary (valuesIn 3 imaginary) :=
  Real.exp (ε * q.1) • toPair (I := I) g ho hA (v q.1) q.2

end FurtherProofs.InstantonKnot.Official
