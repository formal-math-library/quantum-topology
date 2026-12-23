import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingMeets
import Canon.Published.Combinatorics.NoncrossingAtom

/-!
# The noncrossing partitions with a single edge

The noncrossing partition whose only block with more than one point is the pair of `i` and `j` is
defined twice: as the finest partition with `i` and `j` in one block, in
`NoncrossingPartition.singleBlock`, and as a restriction of the partition with one block, in
`Published.Combinatorics.NoncrossingPartition.atom`. The two are the same.

## Main result

* `Published.Links.NoncrossingAtom.singleBlock_eq`: the two partitions are equal.
-/

namespace Published.Links.NoncrossingAtom

open Published.Combinatorics.NoncrossingPartition (atom)

/-- **The noncrossing partitions with a single edge agree**: `NoncrossingPartition.singleBlock` and
`Published.Combinatorics.NoncrossingPartition.atom` are equal, for all points `i` and `j`. For
`i = j` both are the partition into single points. -/
theorem singleBlock_eq {n : ℕ} (i j : Fin n) :
    NoncrossingPartition.singleBlock i j = atom i j := by
  have h : (NoncrossingPartition.singleBlock i j).1 i j :=
    NoncrossingPartition.singleBlock_le_iff.1 le_rfl
  refine le_antisymm
    (NoncrossingPartition.singleBlock_le_iff.2 (.inr ⟨.inl rfl, .inr rfl, trivial⟩)) ?_
  rintro x y (rfl | ⟨rfl | rfl, rfl | rfl, -⟩)
  exacts [Setoid.refl' _ _, Setoid.refl' _ _, h, Setoid.symm' _ h, Setoid.refl' _ _]

end Published.Links.NoncrossingAtom
