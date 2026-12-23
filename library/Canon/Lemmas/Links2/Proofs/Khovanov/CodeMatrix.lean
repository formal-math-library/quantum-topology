import Canon.Khovanov.Homology
import Canon.Lemmas.StatementNotions.Mutation.CodeComplex

/-!
# The matrix of the Khovanov differential modulo two

The proof that Khovanov homology over the field with two elements is invariant under mutation uses
the matrix of the differential on enhanced states. It is the matrix of the official differential
over that field.
-/

namespace Published2.Links.Khovanov

open Diagram KhovanovB

variable (D : PD)

/-- The matrix of the proof acts on the chains with coefficients modulo two as the official Khovanov
differential. -/
theorem vecMulLinear_codeMatrix : (codeMatrix D).vecMulLinear = differential (ZMod 2) D :=
  rfl

/-- The entries of the matrix of the proof are the official coefficients modulo two: the entry at
`x` and `y` is the coefficient of `y` in the differential of `x`. -/
theorem codeMatrix_apply [DecidableEq (EnhancedState D)] (x y : EnhancedState D) :
    codeMatrix D x y = differential (ZMod 2) D (Pi.single x 1) y := by
  rw [← vecMulLinear_codeMatrix, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  rfl

end Published2.Links.Khovanov
