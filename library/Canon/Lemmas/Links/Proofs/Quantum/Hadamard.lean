import Canon.Lemmas.Quantum.NLTS.Depth.Uncertainty
import Canon.Published.Quantum.HadamardOn

/-!
# The Hadamard gate on one qubit and on several

The Hadamard gate is a unitary matrix `QuantumComputing.hadamard` with rows and columns named by the
bit strings of length one, and a matrix `Quantum.NLTS.hadamardBit` with rows and columns named by
the bits. The operator that applies it to several qubits of a register is given by a set of qubits
or by a list of qubits without repetition. The two versions agree.

## Main results

* `Published.Links.Hadamard.reindex_hadamard`: the gate.
* `Published.Links.Hadamard.coe_hadamardOn`: the gate on several qubits of a register.
* `Published.Links.Hadamard.hadamardOn_eq_coe`: every set of qubits can be listed.
-/

namespace Published.Links.Hadamard

open _root_.Quantum

/-- **The Hadamard gate.** The matrix of the gate `QuantumComputing.hadamard` is
`Quantum.NLTS.hadamardBit`, when a bit string of length one is named by its only bit. -/
theorem reindex_hadamard :
    Matrix.reindex (Equiv.funUnique (Fin 1) (ZMod 2)) (Equiv.funUnique (Fin 1) (ZMod 2))
      (QuantumComputing.hadamard : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) =
        NLTS.hadamardBit := by
  ext a b
  simp only [NLTS.hadamardBit, ← Complex.ofReal_inv]
  fin_cases a <;> fin_cases b
  exacts [(mul_one _).symm, (mul_one _).symm, (mul_one _).symm, (mul_neg_one _).symm]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **The Hadamard gate on several qubits.** The operator `Quantum.NLTS.hadamardOn v` for the qubits
`v k` of a register is the operator `Published.Quantum.hadamardOn` for the set of these qubits. -/
theorem coe_hadamardOn (v : κ ↪ ι) :
    (NLTS.hadamardOn v : QubitSpace ι →L[ℂ] QubitSpace ι) =
      Published.Quantum.hadamardOn (Finset.univ.map v) := by
  refine congrArg tensorOp (funext fun i => ?_)
  rw [NLTS.hadamardFactors, ← reindex_hadamard]
  rfl

/-- For every set `S` of qubits of a register, the operator `Published.Quantum.hadamardOn S` is
`Quantum.NLTS.hadamardOn` for the inclusion of `S`. -/
theorem hadamardOn_eq_coe (S : Finset ι) :
    Published.Quantum.hadamardOn S = NLTS.hadamardOn (Function.Embedding.subtype (· ∈ S)) := by
  rw [coe_hadamardOn]
  congr 1
  ext
  simp

end Published.Links.Hadamard
