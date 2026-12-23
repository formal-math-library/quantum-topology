/-
The exchange relation of the lowering currents of a quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Ordering
import Canon.Published.QuantumGroup.CurrentExchange

/-!
# The exchange relation of the lowering currents

The operators by which the generators of a quantum loop algebra act on a space contain the modes of
the lowering currents. Their exchange relation is that of the Drinfeld currents, with the sign of
the lowering currents.

* `Published.Links.CurrentExchange.hasCurrentExchange_iff`: the two relations are the same.
-/

namespace Published.Links.CurrentExchange

open _root_.QuantumGroup (CartanDatum)

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : CartanDatum I} {q : Kˣ}

/-- The relation `QuantumAffine.LoopAction.HasCurrentExchange` of the operators `A`, for the matrix
and the symmetrizers of a Cartan datum, is the exchange relation
`Published.QuantumGroup.HasCurrentExchange` of the modes of the lowering currents of `A`. -/
theorem hasCurrentExchange_iff (A : QuantumAffine.LoopAction D.cartan D.d q V) :
    A.HasCurrentExchange ↔ Published.QuantumGroup.HasCurrentExchange D q (-1) A.xMinus := by
  simp only [QuantumAffine.LoopAction.HasCurrentExchange,
    Published.QuantumGroup.HasCurrentExchange, CartanDatum.pairing, Units.smul_def, Units.val_neg,
    Units.val_one, neg_mul, one_mul]

end Published.Links.CurrentExchange
