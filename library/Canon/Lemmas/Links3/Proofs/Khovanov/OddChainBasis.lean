import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Published3.Khovanov.OddChainBasis

/-!
# The basis of enhanced states of the odd Khovanov chain group

The official basis `Published3.OddKhovanov.chainBasis` of the odd Khovanov chain group depends on an
order of the circles of every resolution. In the proofs an order is chosen once and for all,
`KhovanovOdd.chosenOrder`, and `KhovanovOdd.chainBasis` is the official basis for this order.
-/

namespace Published3.Links.OddChainBasis

open Module Diagram KhovanovB

universe u

/-- **The standard basis of the odd chain group.** The basis of the proofs is the official one for
the chosen orders of the circles. -/
theorem chainBasis_eq (R : Type u) [CommRing R] (D : PD) :
    KhovanovOdd.chainBasis R D =
      letI := fun s : D.State => KhovanovOdd.chosenOrder (D.Circle s)
      Published3.OddKhovanov.chainBasis R D := by
  refine Basis.eq_of_apply_eq fun x => ?_
  rw [KhovanovOdd.chainBasis_apply, KhovanovOdd.labelBasis_apply, OddKhovanov.chainBasis,
    Basis.reindex_apply, Pi.basis_apply]
  rfl

end Published3.Links.OddChainBasis
