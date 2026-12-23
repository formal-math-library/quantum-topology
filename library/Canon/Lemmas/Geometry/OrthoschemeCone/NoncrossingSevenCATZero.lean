/-
The orthoscheme cones of noncrossing partitions of seven points are CAT(0).
-/
import Canon.Lemmas.Combinatorics.NoncrossingTurningSeven
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingSixCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingTurningCATZero
import Mathlib.Algebra.Field.ZMod

/-!
# CAT(0) cones for seven points

Among seven points every failing pair shares with every chain the product set of two adjacent
points, so turning gives the step from six points.

## Main results

* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_seven`: all cones for seven points.
-/

open Set

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

/-- **The orthoscheme cones of noncrossing partitions of seven points are CAT(0).** -/
theorem hasGeodesics_and_isCATZeroSet_univ_seven [Fintype (NoncrossingPartition 7)]
    {a b : NoncrossingPartition 7} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone 6 rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone 6 rank a b)) := by
  have : Fintype (NoncrossingPartition 6) := Fintype.ofFinite _
  refine hasGeodesics_and_isCATZeroSet_univ_of_turning (K := ZMod 2)
    (fun a b h => hasGeodesics_and_isCATZeroSet_univ_six h) (fun u u' D hD _ hfail => ?_) hab
  obtain ⟨i, j, hij, h⟩ := exists_adjacent_of_turning_seven hD hfail
  exact ⟨i, j, by unfold Adjacent; clear h; revert hij; revert i j; decide,
     fun z hz => (h z (.inl hz)).imp le_separate_iff.2 id,
    fun z hz => (h z (.inr hz)).imp le_separate_iff.2 id⟩

end NoncrossingPartition
