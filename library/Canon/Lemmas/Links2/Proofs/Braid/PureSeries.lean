import Canon.Bridge.Proofs.Braid.Pure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxValue

/-!
# The lower central series of the pure braids, in two versions

`Canon.BraidGroup.pureSeries m r` is the term `r` of the lower central series of the pure braids on
`m` strands, inside the braid group `Canon.BraidGroup m`. For the braid group `Braid.BraidGroup m`
the same term is Mathlib's `Subgroup.lowerCentralSeries` of the subgroup `Braid.PureBraidGroup m`.
The isomorphism of the two braid groups that keeps the Artin generators carries one onto the other.

## Main results

* `Published2.Links.Braid.map_lowerCentralSeries_pureBraidGroup`: the two series correspond.
-/

namespace Published2.Links.Braid

/-- **The lower central series of the pure braids agree.** The isomorphism of the braid groups that
keeps the Artin generators maps each term of the lower central series of `Braid.PureBraidGroup m`
onto the term of `Canon.BraidGroup.pureSeries m` with the same index. -/
theorem map_lowerCentralSeries_pureBraidGroup (m r : ℕ) :
    ((_root_.Braid.PureBraidGroup m).lowerCentralSeries r).map
        (Bridge.Braid.groupEquiv m).toMonoidHom =
      Canon.BraidGroup.pureSeries m r := by
  rw [Subgroup.map_lowerCentralSeries, _root_.Braid.map_groupEquiv_pureBraidGroup]
  rfl

end Published2.Links.Braid
