/-
The orthoscheme cones of noncrossing partitions of at most five points are CAT(0).
-/
import Canon.Lemmas.Combinatorics.NoncrossingTurningFive
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingLoops
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingTurningCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.Recursion
import Mathlib.Algebra.Field.ZMod

/-!
# CAT(0) cones for at most five points

Up to four points by induction on the rank, as the slices have no short loop; among five points
every failing pair shares with every chain the product set of two adjacent points, so turning
gives the last step.

## Main results

* `NoncrossingPartition.isCATZeroSet_univ_cone_of_le_five`: all cones for at most five points.
-/

open Set

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

variable {n : ℕ}

/-- The orthoscheme cones of noncrossing partitions of at most four points are CAT(0). -/
theorem isCATZeroSet_univ_cone_of_le_four [Fintype (NoncrossingPartition n)] (hn4 : n ≤ 4)
    {a b : NoncrossingPartition n} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone (n - 1) rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (n - 1) rank a b)) :=
  hasGeodesics_and_isCATZeroSet_univ strictMono_rank rank_le_pred (k := rank b)
    (fun _ _ _ _ _ _ => not_isShortLoop_of_le_four hn4) hab (Nat.le_add_left _ _)

/-- **The orthoscheme cones of noncrossing partitions of at most five points are CAT(0).** -/
theorem isCATZeroSet_univ_cone_of_le_five [Fintype (NoncrossingPartition n)] (hn5 : n ≤ 5)
    {a b : NoncrossingPartition n} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone (n - 1) rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (n - 1) rank a b)) := by
  rcases hn5.lt_or_eq with h | rfl
  · exact isCATZeroSet_univ_cone_of_le_four (by omega) hab
  have : Fintype (NoncrossingPartition 4) := Fintype.ofFinite _
  refine hasGeodesics_and_isCATZeroSet_univ_of_turning (K := ZMod 2)
    (fun a b h => isCATZeroSet_univ_cone_of_le_four le_rfl h) (fun u u' D hD _ hfail => ?_) hab
  obtain ⟨i, j, hij, h⟩ := exists_adjacent_of_turning_five hD hfail
  exact ⟨i, j, by unfold Adjacent; clear h; revert hij; revert i j; decide,
    fun z hz => (h z (.inl hz)).imp le_separate_iff.2 id,
    fun z hz => (h z (.inr hz)).imp le_separate_iff.2 id⟩

end NoncrossingPartition
