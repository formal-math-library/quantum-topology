/-
Five elements of a group that satisfy the braid relations.
-/
import Canon.Published2.Braid.Family
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities

/-!
# Five elements that satisfy the braid relations

The proofs on the mapping class group state the braid relations for five consecutive elements of a
chain.  They are the official relations of the braid group on six strands.

## Main results

* `Published2.Links.Braid.isBraidFive_iff`: the two conditions agree.
-/

namespace Published2.Links.Braid

/-- **The braid relations of a chain of five** are the official ones, in every group. -/
theorem isBraidFive_iff {G : Type*} [Group G] {a : Fin 5 → G} :
    Surface.Wajnryb.IsBraidFive a ↔ Published2.Braid.IsBraidFamily a :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end Published2.Links.Braid
