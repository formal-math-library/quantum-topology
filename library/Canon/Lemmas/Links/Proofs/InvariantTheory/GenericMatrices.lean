import Canon.Lemmas.InvariantTheory.TraceRelations
import Canon.Published.InvariantTheory.GenericMatrices

/-!
# Generic matrices over a field

The second fundamental theorem for the invariants of `n × n` matrices uses the generic matrices
`InvariantTheory.genMatrix` over a field, with rows and columns numbered by `Fin n`, and the values
`InvariantTheory.wordMatrix` of the words at them. They are the official notions at `Fin n`.

## Main results

* `Published.Links.GenericMatrices.genMatrix_eq`: the two generic matrices of a letter agree.
* `Published.Links.GenericMatrices.wordMatrix_eq`: so do the two evaluations of words.
-/

namespace Published.Links.GenericMatrices

variable {K : Type*} [Field K] {n : ℕ} {I : Type*}

/-- The generic matrix `InvariantTheory.genMatrix` of a letter over a field is
`Published.InvariantTheory.genericMatrix` with rows and columns numbered by `Fin n`. -/
theorem genMatrix_eq (i : I) :
    _root_.InvariantTheory.genMatrix K n i =
      Published.InvariantTheory.genericMatrix (Fin n) K i :=
  rfl

/-- The evaluation `InvariantTheory.wordMatrix` of words at the generic matrices over a field is
`Published.InvariantTheory.wordMatrix` with rows and columns numbered by `Fin n`. -/
theorem wordMatrix_eq :
    _root_.InvariantTheory.wordMatrix K n (L := I) =
      Published.InvariantTheory.wordMatrix (Fin n) K :=
  rfl

end Published.Links.GenericMatrices
