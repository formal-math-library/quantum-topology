import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.Graph.Transfer.Dual

/-!
# Noncrossing partitions of a row of sites

The partitions that the transfer matrices of a row of sites call noncrossing are the official
noncrossing partitions, for every number of sites.

## Main results

* `Published2.Links.Combinatorics.isNoncrossing_iff`
* `Published2.Links.Combinatorics.range_val_noncrossingPartition`
-/

namespace Published2.Links.Combinatorics

variable {n : ℕ}

/-- For every number `n` of sites, a partition of the sites `0, …, n - 1` is noncrossing in the
sense of the transfer matrices exactly when it is a noncrossing partition in the official sense:
in both versions no two different blocks have sites `a < b < c < d` with `a`, `c` in the one and
`b`, `d` in the other. -/
theorem isNoncrossing_iff (P : Setoid (Fin n)) :
    Graph.Transfer.IsNoncrossing P ↔ P.IsNoncrossing :=
  Iff.rfl

/-- The partitions of `n` sites that are noncrossing for the transfer matrices are the elements of
the official poset `NoncrossingPartition n`. -/
theorem range_val_noncrossingPartition :
    Set.range (Subtype.val : NoncrossingPartition n → Setoid (Fin n)) =
      {P | Graph.Transfer.IsNoncrossing P} :=
  Subtype.range_coe

end Published2.Links.Combinatorics
