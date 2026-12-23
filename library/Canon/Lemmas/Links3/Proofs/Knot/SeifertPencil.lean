import Canon.Lemmas.SEquivalence.Pairing
import Canon.Published3.Knot.SeifertPencil

/-!
# The matrices `T V - Vᵀ` and `V - T Vᵀ` of a Seifert matrix

The proofs on the forms of Seifert matrices use `Matrix.seifertRel V` and `Matrix.seifertForm K V`.
These are the official matrices `Published3.alexanderMatrix V` and `Published3.seifertPencil K V`.

## Main results

* `Published3.Links.SeifertPencil.seifertRel_eq`: the relations of the Alexander module.
* `Published3.Links.SeifertPencil.seifertForm_eq`: the matrix of the Blanchfield pairing.
-/

open LaurentPolynomial

namespace Published3.Links.SeifertPencil

variable {ι : Type}

/-- **The relations** of a Seifert matrix are its Alexander matrix `T V - Vᵀ`. -/
theorem seifertRel_eq (V : Matrix ι ι ℤ) : V.seifertRel = alexanderMatrix V :=
  rfl

/-- **The matrix of the form** of a Seifert matrix, with entries in a field that contains the
Laurent polynomials, is `V - T Vᵀ`. -/
theorem seifertForm_eq (K : Type) [Field K] [Algebra ℤ[T;T⁻¹] K] (V : Matrix ι ι ℤ) :
    V.seifertForm K = seifertPencil K V := by
  ext i j
  simp [Matrix.seifertForm_eq, seifertPencil, Algebra.smul_def, mul_comm]

end Published3.Links.SeifertPencil
