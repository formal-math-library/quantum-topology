import Canon.Lemmas.Combinatorics.NoncrossingRank
import Canon.Published.Combinatorics.NoncrossingPartition

/-!
# The lattice of noncrossing partitions

The extreme elements, the meet and the rank of the noncrossing partitions of `n` points are defined
in the namespaces `NoncrossingPartition` and `Published.Combinatorics.NoncrossingPartition`. They
are the same: only the blocks are counted in two ways, as the elements of the quotient and as the
equivalence classes.

## Main results

* `Published.Links.NoncrossingPartition.discrete_eq`: the partitions into singletons are equal.
* `Published.Links.NoncrossingPartition.indiscrete_eq`: the partitions with one block are equal.
* `Published.Links.NoncrossingPartition.meet_eq`: the meets of two partitions are equal.
* `Published.Links.NoncrossingPartition.rank_eq`: the ranks of a partition are equal.
-/

namespace Published.Links.NoncrossingPartition

open Published.Combinatorics.NoncrossingPartition (singletons oneBlock)

variable {n : ℕ}

variable (n) in
/-- The partition `NoncrossingPartition.discrete n` is
`Published.Combinatorics.NoncrossingPartition.singletons n`: each of its blocks is a point. -/
theorem discrete_eq : _root_.NoncrossingPartition.discrete n = singletons n :=
  rfl

variable (n) in
/-- The partition `NoncrossingPartition.indiscrete n` is
`Published.Combinatorics.NoncrossingPartition.oneBlock n`: all points lie in one block. -/
theorem indiscrete_eq : _root_.NoncrossingPartition.indiscrete n = oneBlock n :=
  rfl

/-- The meets `NoncrossingPartition.meet` and `Published.Combinatorics.NoncrossingPartition.meet` of
two noncrossing partitions are equal. -/
theorem meet_eq (p q : _root_.NoncrossingPartition n) :
    p.meet q = Combinatorics.NoncrossingPartition.meet p q :=
  rfl

/-- The ranks `NoncrossingPartition.rank` and `Published.Combinatorics.NoncrossingPartition.rank` of
a noncrossing partition are equal. -/
theorem rank_eq (p : _root_.NoncrossingPartition n) :
    p.rank = Combinatorics.NoncrossingPartition.rank p := by
  rw [_root_.NoncrossingPartition.rank, Combinatorics.NoncrossingPartition.rank,
    ← Nat.card_coe_set_eq, Nat.card_congr (Setoid.quotientEquivClasses p.1)]

end Published.Links.NoncrossingPartition
