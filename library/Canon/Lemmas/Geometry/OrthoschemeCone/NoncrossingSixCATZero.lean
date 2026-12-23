/-
The orthoscheme cones of noncrossing partitions of six points are CAT(0).
-/
import Canon.Lemmas.Combinatorics.NoncrossingTurningSix
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingCATZero

/-!
# CAT(0) cones for six points

Among six points every failing pair shares with every chain the product set of two adjacent
points, so turning gives the step from five points.

## Main results

* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_six`: all cones for six points.
-/

open Set

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

/-- **The orthoscheme cones of noncrossing partitions of six points are CAT(0).** -/
theorem hasGeodesics_and_isCATZeroSet_univ_six [Fintype (NoncrossingPartition 6)]
    {a b : NoncrossingPartition 6} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone 5 rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone 5 rank a b)) := by
  have : Fintype (NoncrossingPartition 5) := Fintype.ofFinite _
  refine hasGeodesics_and_isCATZeroSet_univ_of_turning (K := ZMod 2)
    (fun a b h => isCATZeroSet_univ_cone_of_le_five le_rfl h) (fun u u' D hD _ hfail => ?_) hab
  obtain ⟨i, j, hij, h⟩ := exists_adjacent_of_turning_six hD hfail
  exact ⟨i, j, by unfold Adjacent; clear h; revert hij; revert i j; decide,
    fun z hz => (h z (.inl hz)).imp le_separate_iff.2 id,
    fun z hz => (h z (.inr hz)).imp le_separate_iff.2 id⟩

end NoncrossingPartition
