/-
The pull-back of a measure by a local homeomorphism.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The pull-back of a measure by a local homeomorphism

A local homeomorphism `f : E → Y` pulls a measure on `Y` back to `E`. A set that `f` sends
injectively to `Y` has the measure of its image; in general a set has the integral of the number of
its points over a point of `Y` as its measure.

## Main definition and results

* `Published2.PullbackMeasure.pullback ν hf`: the pull-back of the measure `ν`.
* `Published2.PullbackMeasure.measurable_encard`: the number of the points of a measurable set over
  a point is a measurable function.
-/

open MeasureTheory Set Function Topology
open scoped ENNReal

namespace Published2.PullbackMeasure

variable {E Y : Type*} {f : E → Y}

/-- The number of points of a countable disjoint union is the sum of the numbers of points. -/
theorem encard_iUnion {C : ℕ → Set E} (hC : Pairwise (Disjoint on C)) :
    ((⋃ n, C n).encard : ℝ≥0∞) = ∑' n, ((C n).encard : ℝ≥0∞) := by
  let _ : MeasurableSpace E := ⊤
  have h (s : Set E) : ((s.encard : ℕ∞) : ℝ≥0∞) = Measure.count s :=
    (Measure.count_apply MeasurableSpace.measurableSet_top).symm
  simp only [h]
  exact measure_iUnion hC fun _ => MeasurableSpace.measurableSet_top

/-- If `f` is injective on `D`, the number of the points of `D` over a point is one on the image of
`D` and zero outside it. -/
theorem encard_inter_preimage_of_injOn {D : Set E} (hD : InjOn f D) (y : Y) :
    ((D ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = (f '' D).indicator 1 y := by
  by_cases hy : y ∈ f '' D
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [indicator_of_mem (mem_image_of_mem f hx), show D ∩ f ⁻¹' {f x} = {x} from
      Subset.antisymm (fun z hz => hD hz.1 hx hz.2) (singleton_subset_iff.2 ⟨hx, rfl⟩)]
    simp
  · rw [indicator_of_notMem hy, show D ∩ f ⁻¹' {y} = ∅ from
      eq_empty_of_forall_notMem fun x hx => hy ⟨x, hx.1, hx.2⟩]
    simp

/-- If `f` is injective on `D`, the integral of the number of the points of `D` over a point is the
measure of the image of `D`. -/
theorem lintegral_encard_of_injOn [MeasurableSpace Y] (ν : Measure Y) {D : Set E} (hD : InjOn f D)
    (hm : MeasurableSet (f '' D)) :
    ∫⁻ y, ((D ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν = ν (f '' D) := by
  simp only [encard_inter_preimage_of_injOn hD]
  exact lintegral_indicator_one hm

/-- If a space is cut into pieces on which `f` is injective, the number of the points of a set `B`
over a point is the number of the pieces of `B` whose image contains the point. -/
theorem encard_inter_preimage_eq_tsum {A : ℕ → Set E} (hd : Pairwise (Disjoint on A))
    (hu : ⋃ n, A n = univ) (hi : ∀ n, InjOn f (A n)) (B : Set E) (y : Y) :
    ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = ∑' n, (f '' (B ∩ A n)).indicator 1 y := by
  have h : B ∩ f ⁻¹' {y} = ⋃ n, B ∩ A n ∩ f ⁻¹' {y} := by
    rw [← iUnion_inter, ← inter_iUnion, hu, inter_univ]
  rw [h, encard_iUnion fun m n hmn => (hd hmn).mono (fun _ h => h.1.2) fun _ h => h.1.2]
  exact tsum_congr fun n => encard_inter_preimage_of_injOn ((hi n).mono inter_subset_right) y

variable [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A second countable space with a local homeomorphism `f` is cut into countably many measurable
pieces on which `f` is injective and sends measurable sets to measurable sets. -/
theorem exists_pieces (hf : IsLocalHomeomorph f) : ∃ A : ℕ → Set E, Pairwise (Disjoint on A) ∧
    ⋃ n, A n = univ ∧ (∀ n, InjOn f (A n)) ∧
      ∀ n B, MeasurableSet B → MeasurableSet (f '' (B ∩ A n)) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => ∅, fun _ _ _ => disjoint_bot_left, by simp [eq_univ_iff_forall],
      fun _ => injOn_empty f, fun _ _ _ => by simp⟩
  choose e he hfe using hf
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun x =>
    (e x).open_source.mem_nhds (he x)
  obtain ⟨x₁, hx₁, -⟩ := mem_iUnion₂.1 (hsU ▸ mem_univ x₀)
  obtain ⟨x, rfl⟩ := hs.exists_eq_range ⟨x₁, hx₁⟩
  have hsub (n : ℕ) : disjointed (fun n => (e (x n)).source) n ⊆ (e (x n)).source :=
    disjointed_subset _ n
  have hm := MeasurableSet.disjointed fun n => (e (x n)).open_source.measurableSet
  refine ⟨disjointed fun n => (e (x n)).source, disjoint_disjointed _, ?_, fun n => ?_,
    fun n B hB => ?_⟩
  · rw [iUnion_disjointed, ← hsU, biUnion_range]
  · rw [hfe (x n)]
    exact (e (x n)).injOn.mono (hsub n)
  · have h := (e (x n)).isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image'
      ((hB.inter (hm n)).preimage measurable_subtype_coe)
    rw [image_domRestrict, inter_eq_left.2 (inter_subset_right.trans (hsub n))] at h
    rw [hfe (x n)]
    exact h

/-- The number of the points of a measurable set over a point is a measurable function of the
point. -/
theorem measurable_encard (hf : IsLocalHomeomorph f) {B : Set E} (hB : MeasurableSet B) :
    Measurable fun y => ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  obtain ⟨A, hd, hu, hi, hA⟩ := exists_pieces hf
  simp only [encard_inter_preimage_eq_tsum hd hu hi B]
  exact Measurable.tsum fun n => measurable_one.indicator (hA n B hB)

/-- The **pull-back of a measure** by a local homeomorphism `f` of a second countable space: the
measure of a set `B` is the integral of the number of the points of `B` over a point. -/
noncomputable def pullback (ν : Measure Y) (hf : IsLocalHomeomorph f) : Measure E :=
  Measure.ofMeasurable (fun B _ => ∫⁻ y, ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν) (by simp)
    fun B hB hd => by
      rw [← lintegral_tsum fun n => (measurable_encard hf (hB n)).aemeasurable]
      refine lintegral_congr fun y => ?_
      rw [iUnion_inter, encard_iUnion fun m n hmn =>
        (hd hmn).mono inter_subset_left inter_subset_left]

theorem pullback_apply (ν : Measure Y) (hf : IsLocalHomeomorph f) {B : Set E}
    (hB : MeasurableSet B) :
    pullback ν hf B = ∫⁻ y, ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν :=
  Measure.ofMeasurable_apply B hB

end Published2.PullbackMeasure
