/-
Overlaps of the charts of an atlas adapted to the Nahm pole.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Overlaps of charts on the interior

The region of a chart is an open set of the coordinate space, and a change of coordinates carries
the part of it over another core differentiably into the region of the other chart, so null sets
pull back to null sets.

## Main results

* `KapustinWitten.Atlas.isOpen_region`: regions are open.
* `KapustinWitten.Atlas.change_mem_region`: changes of coordinates respect regions.
* `KapustinWitten.Atlas.ae_comp_change`: what holds almost everywhere in one region holds almost
  everywhere on overlaps after a change of coordinates.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  (𝒰 : Atlas P o)

namespace Atlas

/-- The part of the region of the chart `c` over the core of the chart `d`. -/
def overlap (c d : Fin 𝒰.size) : Set Coord :=
  𝒰.region c ∩ param (𝒰.chart c) ⁻¹' 𝒰.core d

theorem isOpen_region_inter_preimage (c : Fin 𝒰.size) {U : Set W} (hU : IsOpen U) :
    IsOpen (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' U ∩ {z | 0 < z 3}) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hdom : domain (𝒰.chart c) ∈ 𝓝 z := mem_of_superset
    ((isOpen_domain_inter_pos (𝒰.chart c)).mem_nhds ⟨hz.1.1, hz.2⟩) inter_subset_left
  have hcont : ContinuousWithinAt (param (𝒰.chart c)) (domain (𝒰.chart c)) z :=
    (((𝒰.chart c).continuousOn_extend_symm _ hz.1.1).comp reorder.continuous.continuousWithinAt
      fun y hy => hy)
  have hpre := (hcont.continuousAt hdom).preimage_mem_nhds (hU.mem_nhds hz.1.2)
  exact inter_mem (inter_mem hdom hpre)
    ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz.2)

/-- The region of a chart is open. -/
theorem isOpen_region (c : Fin 𝒰.size) : IsOpen (𝒰.region c) :=
  𝒰.isOpen_region_inter_preimage c (𝒰.isOpen_core c)

theorem isOpen_overlap (c d : Fin 𝒰.size) : IsOpen (𝒰.overlap c d) := by
  have h := 𝒰.isOpen_region_inter_preimage c ((𝒰.isOpen_core c).inter (𝒰.isOpen_core d))
  convert h using 1
  ext z
  simp only [overlap, region, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
  tauto

theorem mem_source_of_mem_core {d : Fin 𝒰.size} {x : W} (hx : x ∈ 𝒰.core d) :
    x ∈ (𝒰.chart d).source :=
  𝒰.closure_core_subset d (subset_closure hx)

theorem param_change {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) :
    param (𝒰.chart d) (𝒰.change c d z) = param (𝒰.chart c) z :=
  param_coords (𝒰.mem_source_of_mem_core hz.2)

theorem change_change {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) :
    𝒰.change d c (𝒰.change c d z) = z := by
  rw [change, 𝒰.param_change hz, coords_param hz.1.1.1]

/-- A change of coordinates is differentiable on the overlap. -/
theorem differentiableOn_change (c d : Fin 𝒰.size) :
    DifferentiableOn ℝ (𝒰.change c d) (𝒰.overlap c d) := by
  have h := ((𝓡∂ 4).contDiffOn_extendCoordChange (𝒰.isOrientedChart c).1
    (𝒰.isOrientedChart d).1).differentiableOn (by simp)
  refine reorder.symm.differentiable.comp_differentiableOn
    (h.comp reorder.differentiable.differentiableOn fun z hz => ?_)
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    OpenPartialHomeomorph.extend_source]
  exact ⟨hz.1.1.1, 𝒰.mem_source_of_mem_core hz.2⟩

/-- A change of coordinates carries the overlap into the region of the other chart. -/
theorem change_mem_region {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d) :
    𝒰.change c d z ∈ 𝒰.region d := by
  have hdom : 𝒰.change c d z ∈ domain (𝒰.chart d) :=
    coords_mem_domain (𝒰.mem_source_of_mem_core hz.2)
  exact ⟨⟨hdom, by rw [mem_preimage, 𝒰.param_change hz]; exact hz.2⟩,
    (coords_param_pos_iff (𝒰.isOrientedChart c).1 (𝒰.isOrientedChart d).1 hz.1.1.1
      (𝒰.mem_source_of_mem_core hz.2)).2 hz.1.2⟩

/-- What holds almost everywhere in a region holds almost everywhere on an overlap after the
change of coordinates. -/
theorem ae_comp_change (c d : Fin 𝒰.size) {p : Coord → Prop}
    (h : ∀ᵐ w ∂volume.restrict (𝒰.region d), p w) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
      p (𝒰.change c d z) := by
  rw [ae_restrict_iff' (𝒰.isOpen_region d).measurableSet, ae_iff] at h
  rw [ae_restrict_iff' (𝒰.isOpen_region c).measurableSet, ae_iff]
  simp only [Classical.not_imp] at h ⊢
  set N := {w | w ∈ 𝒰.region d ∧ ¬p w} ∩ 𝒰.overlap d c
  have hN : volume N = 0 := measure_mono_null inter_subset_left h
  refine measure_mono_null (fun z hz => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((𝒰.differentiableOn_change d c).mono inter_subset_right) hN)
  have hz' : z ∈ 𝒰.overlap c d := ⟨hz.1, hz.2.1⟩
  refine ⟨𝒰.change c d z, ⟨⟨𝒰.change_mem_region hz', hz.2.2⟩, 𝒰.change_mem_region hz', ?_⟩,
    𝒰.change_change hz'⟩
  rw [mem_preimage, 𝒰.param_change hz']
  exact hz.1.1.2

end Atlas

end KapustinWitten
