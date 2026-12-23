import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.QuantumGroup.WeightModule

/-!
# The pairing of a weight with the root lattice

A weight with coordinates `x` in the fundamental weights pairs with the root lattice through the
invariant form of a Cartan datum. The library has this pairing for each of its two structures of
Cartan data, `QuantumGroup.CartanDatum` and `Canon.CartanDatum`, which
`QuantumGroup.CartanDatum.toOther` identifies. Here the two pairings are identified.

## Main results

* `Published.Links.WeightPairing.weightPairing_toOther`: the pairings agree for the data of the
  first structure, carried to the second.
* `Published.Links.WeightPairing.weightPairing_eq_weight`: the pairings agree for the data of the
  second structure, carried to the first.
-/

namespace Published.Links.WeightPairing

open QuantumGroup

variable {I : Type*}

/-- **The pairings of a weight with the root lattice agree.** For every Cartan datum `C` and all
coordinates `x` in the fundamental weights, `Canon.CartanDatum.weightPairing` is, as an additive
map on the root lattice, the weight `QuantumGroup.CartanDatum.weight`. -/
theorem weightPairing_toOther (C : CartanDatum I) (x : I → ℤ) :
    (C.toOther.weightPairing x).toAddMonoidHom = C.weight x := by
  ext i
  simp [CartanDatum.weight]

/-- The agreement, starting from a datum `D` of the structure `Canon.CartanDatum`: its pairing
`Canon.CartanDatum.weightPairing` is the weight `QuantumGroup.CartanDatum.weight` of the one datum
that corresponds to `D`. -/
theorem weightPairing_eq_weight (D : Canon.CartanDatum I) (x : I → ℤ) :
    (D.weightPairing x).toAddMonoidHom =
      ((Equiv.ofBijective _ SharedLemmasB.toOther_bijective).symm D).weight x := by
  rw [← weightPairing_toOther]
  exact congrArg (fun E : Canon.CartanDatum I => (E.weightPairing x).toAddMonoidHom)
    ((Equiv.ofBijective _ SharedLemmasB.toOther_bijective).apply_symm_apply D).symm

end Published.Links.WeightPairing
