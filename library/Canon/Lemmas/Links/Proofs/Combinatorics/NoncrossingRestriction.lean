import Canon.Lemmas.Combinatorics.NoncrossingBlocks
import Canon.Published.Combinatorics.NoncrossingRestriction

/-!
# Restricting and extending noncrossing partitions

The restriction of a noncrossing partition to a set of points, and the noncrossing partition with a
new point that is a block by itself, are defined in the namespaces `NoncrossingPartition` and
`Published.Combinatorics.NoncrossingPartition`. They are the same.

## Main results

* `Published.Links.NoncrossingRestriction.keep_eq`: the restrictions are equal.
* `Published.Links.NoncrossingRestriction.addPoint_eq`: the partitions with a new point are equal.
-/

namespace Published.Links.NoncrossingRestriction

open Published.Combinatorics.NoncrossingPartition (restrict insertSingleton)

variable {n : ℕ} (p : NoncrossingPartition n)

/-- **The restrictions of a noncrossing partition agree**: `NoncrossingPartition.keep` and
`Published.Combinatorics.NoncrossingPartition.restrict` are equal, for every partition `p` and every
set `s` of its points. -/
theorem keep_eq (s : Set (Fin n)) : p.keep (· ∈ s) = restrict p s :=
  Subtype.ext (Setoid.ext fun _ _ => or_congr_right (and_comm.trans and_assoc))

/-- **The noncrossing partitions with a new point agree**: `NoncrossingPartition.addPoint` and
`Published.Combinatorics.NoncrossingPartition.insertSingleton` are equal, for every partition `p`
and every place `i` of the new point. -/
theorem addPoint_eq (i : Fin (n + 1)) : p.addPoint i = insertSingleton i p := by
  refine Subtype.ext (Setoid.ext fun a b => ⟨fun h => ?_, ?_⟩)
  · rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨a, rfl⟩
    · exact .inl (NoncrossingPartition.eq_of_addPoint_rel _ p h).symm
    rcases Fin.eq_self_or_eq_succAbove i b with rfl | ⟨b, rfl⟩
    · exact .inl (NoncrossingPartition.eq_of_addPoint_rel _ p ((p.addPoint _).1.symm h))
    · exact .inr ⟨a, b, rfl, rfl, (p.addPoint_rel_succAbove i a b).1 h⟩
  · rintro (rfl | ⟨x, y, rfl, rfl, h⟩)
    · exact (p.addPoint i).1.refl a
    · exact (p.addPoint_rel_succAbove i x y).2 h

end Published.Links.NoncrossingRestriction
