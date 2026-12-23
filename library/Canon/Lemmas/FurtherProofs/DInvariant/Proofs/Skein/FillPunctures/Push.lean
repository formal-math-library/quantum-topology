import Canon.Lemmas.Skein.BandGerm
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Pushing a thin closed set off finitely many points

Let `S` be a Hausdorff smooth manifold without boundary, of finite dimension, with an
orientation `o`, let `C` be a closed subset of `S` with empty interior and `V` a finite subset.
There is a smooth isotopy of orientation-preserving diffeomorphisms of `S`, starting at the
identity, whose end carries every point of `V` to a point outside `C`; the inverse isotopy then
carries `C` into the complement of `V`.  The points of `V` are moved one after the other by the
local pushes of `Surface.exists_localPush`: a small push keeps outside `C` the points that were
moved before, because `C` is closed, and some small push moves the next point out of `C`, because
`C` has empty interior.

The range of a smooth curve in a manifold of dimension at least two is such a set when it is
closed: read in a chart it has Hausdorff dimension at most one.

## Main results

* `FurtherProofs.DInvariant.Manifold.interior_range_eq_empty_of_contMDiff`: the range of a smooth
  curve in a manifold without boundary of dimension at least two has empty interior. -/

open scoped Manifold ContDiff Topology

open Set Metric

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The range of a smooth curve in a manifold without boundary of dimension at least two has
empty interior: read in a chart it has Hausdorff dimension at most one, while every
neighbourhood of a point of the model vector space has the dimension of the space. -/
theorem interior_range_eq_empty_of_contMDiff [BoundarylessManifold I S]
    (hE : 1 < Module.finrank ℝ E) {g : ℝ → S} (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) :
    interior (range g) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  set φ := extChartAt I x with hφ
  -- the range of the curve, read in the chart at `x`, has dimension at most one
  have himg : φ '' (range g ∩ φ.source) = (φ ∘ g) '' (g ⁻¹' φ.source) := by
    ext y
    constructor
    · rintro ⟨z, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨g q, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (φ ∘ g) (g ⁻¹' φ.source) := Skein.contDiffOn_extChartAt_comp hg x
  have hDo : IsOpen (g ⁻¹' φ.source) := Skein.isOpen_preimage_extChartAt_source hg.continuous x
  have hle : dimH (φ '' (range g ∩ φ.source)) ≤ 1 := by
    rw [himg]
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
    · have hat : ContDiffAt ℝ 1 (φ ∘ g) q :=
        ((hsm q hq).contDiffAt (hDo.mem_nhds hq)).of_le (by simp)
      obtain ⟨K, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
    · calc dimH (g ⁻¹' φ.source) ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = Module.finrank ℝ ℝ := Real.dimH_univ_eq_finrank _
        _ = 1 := by simp
  -- a neighbourhood of the image of `x` in the model space lies in it
  have htarget : φ.target ∈ 𝓝 (φ x) := by
    have h1 : φ.target ∈ 𝓝[range I] (φ x) := extChartAt_target_mem_nhdsWithin x
    have h2 : range I ∈ 𝓝 (φ x) :=
      range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (x := x))
    rwa [nhdsWithin_eq_nhds.2 h2] at h1
  have hsymm : φ.symm ⁻¹' interior (range g) ∈ 𝓝 (φ x) := by
    have hcont : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    refine hcont.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rw [hφ, extChartAt_to_inv]
    exact hx
  have hsub : φ.target ∩ φ.symm ⁻¹' interior (range g) ⊆ φ '' (range g ∩ φ.source) := by
    rintro y ⟨hyt, hyi⟩
    exact ⟨φ.symm y, ⟨interior_subset hyi, φ.map_target hyt⟩, φ.right_inv hyt⟩
  have hdim : dimH (φ.target ∩ φ.symm ⁻¹' interior (range g)) = Module.finrank ℝ E :=
    Real.dimH_of_mem_nhds (Filter.inter_mem htarget hsymm)
  have hfin : (Module.finrank ℝ E : ENNReal) ≤ 1 := by
    rw [← hdim]
    exact (dimH_mono hsub).trans hle
  have hfin' : Module.finrank ℝ E ≤ 1 := by exact_mod_cast hfin
  omega

end FurtherProofs.DInvariant.Manifold
