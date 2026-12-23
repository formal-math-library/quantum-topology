/-
The Hausdorff measure of the subsets of a metric space, and maps that increase the distances by at
most a factor.
-/
import Canon.Lemmas.Hyperbolic.HausdorffVolume

/-!
# The Hausdorff measure of a subset of a metric space

For a subset `A` of a metric space, `Hyperbolic.hausdorffVolumeOn d A` is the `d`-dimensional
Hausdorff measure of `A`, in the normalisation of `Hyperbolic.hausdorffVolume`, which is its value
on the whole space. It is monotone, it is continuous along increasing sequences of subsets, and a
map that multiplies the distances between the points of `A` by at most `K` multiplies the measure
of `A` by at most `K ^ d`.

## Main results

* `Hyperbolic.hausdorffVolumeOn_image_le`: the measure of the image under a Lipschitz map.
* `Hyperbolic.hausdorffVolumeOn_iUnion_of_monotone`: continuity along increasing sequences.
-/

open MeasureTheory Measure Set

open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic

/-- The `d`-dimensional Euclidean Hausdorff measure of a subset of a metric space, for the Borel
σ-algebra of its distance. -/
def hausdorffVolumeOn (d : ℕ) {Y : Type*} [EMetricSpace Y] (A : Set Y) : ℝ≥0∞ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  MeasureTheory.Measure.euclideanHausdorffMeasure d A

/-- The Hausdorff measure of the whole space is the total Hausdorff measure. -/
theorem hausdorffVolumeOn_univ (d : ℕ) (Y : Type*) [EMetricSpace Y] :
    hausdorffVolumeOn d (univ : Set Y) = hausdorffVolume d Y :=
  rfl

/-- The Hausdorff measure of subsets is monotone. -/
theorem hausdorffVolumeOn_mono (d : ℕ) {Y : Type*} [EMetricSpace Y] {A B : Set Y} (h : A ⊆ B) :
    hausdorffVolumeOn d A ≤ hausdorffVolumeOn d B :=
  measure_mono h

/-- The Hausdorff measure of the union of an increasing sequence of subsets is the supremum of
their Hausdorff measures. -/
theorem hausdorffVolumeOn_iUnion_of_monotone (d : ℕ) {Y : Type*} [EMetricSpace Y]
    {A : ℕ → Set Y} (h : Monotone A) :
    hausdorffVolumeOn d (⋃ n, A n) = ⨆ n, hausdorffVolumeOn d (A n) :=
  h.measure_iUnion

/-- A map that multiplies the distances between the points of a set `A` by at most `K` multiplies
the `d`-dimensional Hausdorff measure of `A` by at most `K ^ d`. -/
theorem hausdorffVolumeOn_image_le (d : ℕ) {Y Z : Type*} [EMetricSpace Y] [EMetricSpace Z]
    {K : ℝ≥0} {f : Y → Z} {A : Set Y} (h : LipschitzOnWith K f A) :
    hausdorffVolumeOn d (f '' A) ≤ (K : ℝ≥0∞) ^ d * hausdorffVolumeOn d A := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  show (μHE[d] : Measure Z) (f '' A) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure Y) A
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, Measure.smul_apply]
  have h1 := h.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at h1
  calc _ ≤ _ • ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] A) := by gcongr
    _ = _ := by
      rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      ring

end Hyperbolic
