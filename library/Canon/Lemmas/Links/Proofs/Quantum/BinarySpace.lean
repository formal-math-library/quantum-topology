import Canon.Lemmas.Quantum.Stabilizer.BitSpace
import Canon.Published.Stabilizer.BinaryVector

/-!
# The binary space of a group of Pauli operators

The proofs about stabilizer codes write `Quantum.pauliOfBits` for the Pauli operator of a pattern
of bits and `Quantum.bitsSubmodule` for the subspace of the patterns of a group of Pauli operators.
They are `Published.Stabilizer.pauliOfVector` and `Published.Stabilizer.binarySpace`.

## Main results

* `Published.Links.BinarySpace.pauliOfBits_eq`: the two operators of a pattern are equal.
* `Published.Links.BinarySpace.bitsSubmodule_eq`: the two subspaces of a group are equal.
-/

namespace Published.Links.BinarySpace

open Quantum Published.Stabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary operator `Quantum.pauliOfBits v` is the Pauli operator
`Published.Stabilizer.pauliOfVector v`, for every pattern of bits `v`. -/
theorem pauliOfBits_eq (v : ι → ZMod 2 × ZMod 2) : pauliOfBits v = (pauliOfVector v).1 :=
  rfl

/-- For every group `S` of Pauli operators, the subspace `Quantum.bitsSubmodule S` is the binary
space `Published.Stabilizer.binarySpace S`. -/
theorem bitsSubmodule_eq (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
    (hS : S ≤ pauliGroup ι) : bitsSubmodule S hS = binarySpace S := by
  have key (P : pauliGroup ι) : binaryVector P = .ofAdd (pauliBits P.1.1) :=
    congrArg Multiplicative.ofAdd
      ((existsUnique_vector P).choose_spec.2 _ (exists_eq_I_pow_smul_pauliBits P.2)).symm
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hS hs⟩, hs, key _⟩
  · rintro ⟨P, hP, hv⟩
    exact ⟨P.1, hP, (key P).symm.trans hv⟩

end Published.Links.BinarySpace
