/-
The bits of a Pauli operator and its binary vector.
-/
import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.Published.Stabilizer.BinaryVector

/-!
# The bits of a Pauli operator

`Published.Stabilizer.binaryVector` is defined on the Pauli group, whose phases are `1, i, -1, -i`.
`Quantum.pauliBits` is defined on all operators on the space of the register: it ignores every
factor `c ≠ 0`, and it is `0` on the operators that are no multiples of Pauli operators.

## Main results

* `Published.Links.PauliBits.pauliBits_eq_binaryVector`: the two agree on the Pauli group.
* `Published.Links.PauliBits.pauliBits_smul_eq_binaryVector`: the values on all nonzero multiples of
  Pauli operators.
* `Published.Links.PauliBits.pauliBits_eq_zero`: the values on all other operators.
-/

namespace Published.Links.PauliBits

open Quantum Stabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the nonzero multiples `c P` of a Pauli operator `P` the value of `Quantum.pauliBits` is the
binary vector `Published.Stabilizer.binaryVector` of `P`. -/
theorem pauliBits_smul_eq_binaryVector {c : ℂ} (hc : c ≠ 0) (P : pauliGroup ι) :
    pauliBits (c • P.1.1) = (binaryVector P).toAdd := by
  obtain ⟨a, ha⟩ := (existsUnique_vector P).choose_spec.1
  rw [ha, smul_smul]
  exact pauliBits_smul (mul_ne_zero hc (pow_ne_zero a Complex.I_ne_zero)) _ _

/-- **The bits of a Pauli operator.**  On the Pauli group `Quantum.pauliBits` is the binary vector
`Published.Stabilizer.binaryVector`. -/
theorem pauliBits_eq_binaryVector (P : pauliGroup ι) :
    pauliBits P.1.1 = (binaryVector P).toAdd := by
  simpa using pauliBits_smul_eq_binaryVector one_ne_zero P

/-- On an operator that is no nonzero multiple of a Pauli operator `Quantum.pauliBits` is `0`. -/
theorem pauliBits_eq_zero {O : QubitSpace ι →L[ℂ] QubitSpace ι}
    (hO : ∀ (c : ℂ) (P : pauliGroup ι), c ≠ 0 → O ≠ c • P.1.1) : pauliBits O = 0 := by
  refine dif_neg ?_
  rintro ⟨v, c, hc, h⟩
  exact hO c (pauliOfVector v) hc h

end Published.Links.PauliBits
