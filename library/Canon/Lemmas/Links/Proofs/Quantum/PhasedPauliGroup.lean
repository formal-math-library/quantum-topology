import Canon.Lemmas.Quantum.ProtectedGate.PauliLevels
import Canon.Published.Quantum.PhasedPauliGroup

/-!
# The two groups of Pauli operators with arbitrary phases

The group of Pauli operators with arbitrary phases that is used for the Clifford hierarchy is the
published one.

## Main result

* `Published.Links.PhasedPauliGroup.phasePauliGroup_eq`: the two groups are equal.
-/

namespace Published.Links.PhasedPauliGroup

/-- For every register of qubits the subgroup `Quantum.ProtectedGate.phasePauliGroup` of the unitary
operators is equal to the subgroup `Published.Quantum.phasedPauliGroup`. -/
theorem phasePauliGroup_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Quantum.ProtectedGate.phasePauliGroup ι = Published.Quantum.phasedPauliGroup ι :=
  SetLike.ext fun _ => Iff.rfl

end Published.Links.PhasedPauliGroup
