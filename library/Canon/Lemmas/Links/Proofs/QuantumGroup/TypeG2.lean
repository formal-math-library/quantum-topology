import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRootsG2

/-!
# The Cartan datum of type `G₂` in two versions

The library has two structures of Cartan data, in bijection by
`Published.Links.CartanDatum.cartanDatumEquiv`, and a datum of type `G₂` in each. The bijection
carries one to the other: both have the short simple root first.

## Main results

* `Published.Links.CartanDatum.cartanDatumEquiv_typeG2`: the two data of type `G₂` agree.
-/

namespace Published.Links.CartanDatum

/-- The Cartan datum `QuantumGroup.CartanDatum.typeG2` is the Cartan datum
`Canon.CartanDatum.typeG2`: the bijection `cartanDatumEquiv` between the two structures of Cartan
data carries one to the other. -/
theorem cartanDatumEquiv_typeG2 :
    cartanDatumEquiv QuantumGroup.CartanDatum.typeG2 = Canon.CartanDatum.typeG2 :=
  rfl

end Published.Links.CartanDatum
