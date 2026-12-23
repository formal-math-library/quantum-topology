import Canon.Lemmas.Hyperbolic.HausdorffVolume

/-!
# The hyperbolic volume is determined by the hyperbolic distance

The measure `dx dy dt / t³` on the upper half-space is the three-dimensional Hausdorff measure of
the hyperbolic distance, in the normalisation that gives the Lebesgue measure on Euclidean
three-space.  Hence a map between two subsets that keeps the distances keeps the volume.

## Main results

* `Hyperbolic.UpperHalfSpace.hyperbolicVolume_eq_euclideanHausdorffMeasure`
* `Hyperbolic.UpperHalfSpace.hyperbolicVolume_image_of_dist_eq`
-/

open MeasureTheory Measure

namespace Hyperbolic.UpperHalfSpace

/-- **The hyperbolic volume is the three-dimensional Hausdorff measure** of the hyperbolic
distance. -/
theorem hyperbolicVolume_eq_euclideanHausdorffMeasure : hyperbolicVolume = μHE[3] :=
  volume_eq_euclideanHausdorffMeasure

/-- A map between two subsets of hyperbolic space that keeps the distances keeps the volume. -/
theorem hyperbolicVolume_image_of_dist_eq {A : Set UpperHalfSpace}
    {f : UpperHalfSpace → UpperHalfSpace} (hf : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = dist p q) :
    hyperbolicVolume (f '' A) = hyperbolicVolume A :=
  volume_image_of_dist_eq hf

end Hyperbolic.UpperHalfSpace
