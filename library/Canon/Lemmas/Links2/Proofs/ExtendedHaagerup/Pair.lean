import Canon.Lemmas.Links2.Proofs.ExtendedHaagerup.Square
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeavesBelowFive

/-!
# The extended Haagerup pair at its index

The list of the subfactors of small index contains the squares `SmallIndexSubfactors.ehPair` and
`SmallIndexSubfactors.ehPairDual` of the extended Haagerup pair and of its dual.

## Main statements

* `Published2.Links.ExtendedHaagerup.isFourPartiteGraph_ehPair`
* `Published2.Links.ExtendedHaagerup.isFourPartiteGraph_ehPairDual`
-/

open SmallIndexSubfactors

namespace Published2.Links.ExtendedHaagerup

open Published2.Links.SmallIndexSubfactors

/-- The square `ehPair` is the official 4-partite graph of the extended Haagerup pair. -/
theorem isFourPartiteGraph_ehPair :
    IsFourPartiteGraph ehPair Published2.ExtendedHaagerup.pair
      Published2.ExtendedHaagerup.pair.perronFourGraphs principalVertex dualVertex :=
  isFourPartiteGraph_ehGraded _

/-- The square `ehPairDual` is the official 4-partite graph of the dual pair. -/
theorem isFourPartiteGraph_ehPairDual :
    IsFourPartiteGraph ehPairDual Published2.ExtendedHaagerup.pair.swap
      Published2.ExtendedHaagerup.pair.swap.perronFourGraphs ((Equiv.sumComm _ _).trans dualVertex)
      ((Equiv.sumComm _ _).trans principalVertex) :=
  isFourPartiteGraph_ehDual _

end Published2.Links.ExtendedHaagerup
