import Canon.Hopf.FRT.Classical.Datum
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum

/-!
# The Cartan data of graphs and of type A

Under the bijection `Published.Links.CartanDatum.cartanDatumEquiv` between the two structures of
Cartan data, the two versions of the Cartan datum of a simple graph correspond, and so do the two
versions of the Cartan datum of type `A`.

## Main results

* `ofGraph_eq`: the Cartan data of a simple graph.
* `typeA_eq`: the Cartan data of type `A`.
-/

namespace Published.Links.GraphCartanDatum

open CartanDatum (cartanDatumEquiv)

/-- The Cartan datum `Canon.CartanDatum.ofGraph` of a simple graph is the Cartan datum
`KLRAlgebra.graphCartanDatum` of that graph. -/
theorem ofGraph_eq {I : Type*} [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj] :
    Canon.CartanDatum.ofGraph G = cartanDatumEquiv (KLRAlgebra.graphCartanDatum G) := by
  refine (Canon.CartanDatum.mk.injEq ..).mpr ⟨funext₂ fun i j => ?_, rfl⟩
  change _ = KLRAlgebra.graphForm G i j
  rw [KLRAlgebra.graphForm]
  congr

/-- The Cartan datum `Canon.CartanDatum.typeA n` of type `A n` is the Cartan datum
`ClassicalSeries.cartanDatum` of the Lie algebra `sl (n + 1)`. -/
theorem typeA_eq (n : ℕ) :
    Canon.CartanDatum.typeA n = cartanDatumEquiv (ClassicalSeries.cartanDatum .A (n + 1)) :=
  rfl

end Published.Links.GraphCartanDatum
