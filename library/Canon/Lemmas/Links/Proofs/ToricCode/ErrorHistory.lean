import Canon.Lemmas.ToricCode.Detection
import Canon.Published.ToricCode.ErrorHistory

/-!
# The error history of repeated syndrome measurements

The errors of the qubits and the wrong measurements in `T` rounds form the chain
`EdgeTrail.historyChain` on the history graph and the chain `Published.ToricCode.errorHistory` on
the space-time lattice. The graph and the lattice have the same links, listed in two ways, and the
chains are equal.
-/

open EdgeTrail Published.ToricCode

namespace Published.Links.ErrorHistory

/-- **The error histories agree.** The chain `EdgeTrail.historyChain` of the errors `c` of the
qubits and of the wrong measurements `m` is the chain `Published.ToricCode.errorHistory`, under the
bijection of the links of the history graph with those of the space-time lattice. -/
theorem historyChain_eq {Q : SourceTargetQuiver} {T : ℕ} (c : Fin T → Q.I₁ → ZMod 2)
    (m : Fin T → Q.I₀ → ZMod 2) :
    historyChain c m ∘ Equiv.sumProdDistrib Q.I₁ Q.I₀ (Fin T) = errorHistory c m := by
  ext1 ⟨e | x, t⟩ <;> rfl

end Published.Links.ErrorHistory
