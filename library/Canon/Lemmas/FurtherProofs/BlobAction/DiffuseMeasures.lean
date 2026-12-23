/-
Outer measures that tend to zero near points.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Diffuse outer measures

An outer measure on a topological space is diffuse if it tends to zero near each point.  Such
measures tell which parts of a space are small: small parts have small diameter on compact spaces,
and they do not meet all levels of a continuous function.

## Main definitions

* `FurtherProofs.BlobAction.IsDiffuse`

## Main results

* `FurtherProofs.BlobAction.IsDiffuse.exists_image_lt`: sets of small diameter have small measure.
* `FurtherProofs.BlobAction.isDiffuse_levels`: the measure of the levels of a function that meet a
  set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FurtherProofs.BlobAction

variable {X Y : Type*} [TopologicalSpace X] {μ ν : OuterMeasure X} {ε : ℝ≥0∞}

/-- An outer measure is **diffuse** if it tends to zero near each point. -/
def IsDiffuse (μ : OuterMeasure X) : Prop := ∀ x, Tendsto μ (𝓝 x).smallSets (𝓝 0)

theorem IsDiffuse.add (hμ : IsDiffuse μ) (hν : IsDiffuse ν) : IsDiffuse (μ + ν) := fun x => by
  simpa [Pi.add_def] using (hμ x).add (hν x)

theorem IsDiffuse.smul (hμ : IsDiffuse μ) {c : ℝ≥0∞} (hc : c ≠ ∞) : IsDiffuse (c • μ) := fun x => by
  simpa [Pi.smul_def] using ENNReal.Tendsto.const_mul (hμ x) (Or.inr hc)

theorem isDiffuse_iff : IsDiffuse μ ↔ ∀ x, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ U ∈ 𝓝 x, μ U ≤ ε := by
  refine forall_congr' fun x => ENNReal.tendsto_nhds_zero.trans (forall_congr' fun ε => ?_)
  rw [eventually_smallSets' fun s t hst ht => (measure_mono hst).trans ht, gt_iff_lt,
    pos_iff_ne_zero]

theorem IsDiffuse.iSup {J : Type*} [Finite J] {ν : J → OuterMeasure X} (h : ∀ j, IsDiffuse (ν j)) :
    IsDiffuse (⨆ j, ν j) := isDiffuse_iff.2 fun x ε hε => by
  choose U hU hνU using fun j => isDiffuse_iff.1 (h j) x ε hε
  refine ⟨⋂ j, U j, iInter_mem.2 hU, ?_⟩
  rw [OuterMeasure.iSup_apply]
  exact iSup_le fun j => ((ν j).mono (iInter_subset U j)).trans (hνU j)

theorem IsDiffuse.sup (hμ : IsDiffuse μ) (hν : IsDiffuse ν) : IsDiffuse (μ ⊔ ν) := by
  rw [sup_eq_iSup]
  exact .iSup (Bool.forall_bool.2 ⟨hν, hμ⟩)

/-- **Sets of small diameter have small measure.** -/
theorem IsDiffuse.exists_image_lt [PseudoMetricSpace Y] [CompactSpace Y] (hμ : IsDiffuse μ)
    {f : Y → X} (hf : Continuous f) (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ A : Set Y, (∀ x ∈ A, ∀ y ∈ A, dist x y < δ) → μ (f '' A) ≤ ε := by
  choose U hU hμU using fun y => isDiffuse_iff.1 hμ (f y) ε hε
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun y => isOpen_interior (s := f ⁻¹' U y)) fun y _ =>
      mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hf.continuousAt (hU y))⟩
  refine ⟨δ, hδ, fun A hA => ?_⟩
  obtain rfl | ⟨y, hy⟩ := A.eq_empty_or_nonempty
  · simp
  · obtain ⟨z, hz⟩ := h y (mem_univ y)
    refine (measure_mono (image_subset_iff.2 fun x hx => ?_)).trans (hμU z)
    exact interior_subset (hz (hA x hx y hy))

/-- The measure of the levels of a function on `Y` that meet the preimage of a set. -/
theorem isDiffuse_levels [TopologicalSpace Y] [CompactSpace Y] [T2Space X] {g : Y → X}
    (hg : Continuous g) (hfin : ∀ x, (g ⁻¹' {x}).Finite) {f : Y → ℝ} (hf : Continuous f) :
    IsDiffuse (OuterMeasure.map g (OuterMeasure.comap f volume.toOuterMeasure)) := by
  refine isDiffuse_iff.2 fun x ε hε => ?_
  obtain ⟨O, hO, hOo, hOε⟩ := (f '' (g ⁻¹' {x})).exists_isOpen_lt_of_lt (μ := volume) ε
    (((hfin x).image f).measure_zero volume ▸ pos_of_ne_zero hε)
  have h := hg.isClosedMap.eventually_nhds_fiber (p := fun y => f y ∈ O) x fun y hy =>
    hf.continuousAt (hOo.mem_nhds (hO (mem_image_of_mem f hy)))
  refine ⟨_, h, ?_⟩
  simp only [OuterMeasure.map_apply, OuterMeasure.comap_apply, Measure.coe_toOuterMeasure]
  refine (measure_mono (image_subset_iff.2 fun y hy => ?_)).trans hOε.le
  exact hy y rfl

end FurtherProofs.BlobAction
