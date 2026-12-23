import Canon.Lemmas.Graph.Transfer.Dual
import Canon.Published3.Combinatorics.KrewerasComplement

/-!
# The dual partition of the gaps of a row

`Graph.Transfer.gapSetoid` turns a partition of the sites `0, …, m` of a row into a partition of the
`m` gaps between them.  On a circle there is one more gap, after the last site.  The restriction of
the official `Published3.krewerasComplement` to the first `m` gaps is this partition.

## Main result

* `Published3.Links.gapSetoid_eq_comap_krewerasComplement`: the two partitions agree.
-/

namespace Published3.Links

/-- The partition of the gaps of a row that is dual to a partition of its sites is the Kreweras
complement, with the gap after the last site left out. -/
theorem gapSetoid_eq_comap_krewerasComplement {m : ℕ} (P : Setoid (Fin (m + 1))) :
    Graph.Transfer.gapSetoid P = (krewerasComplement P).comap Fin.castSucc := by
  ext g h
  refine forall₃_congr fun a b _ => ?_
  simp only [← not_lt]
  tauto

end Published3.Links
