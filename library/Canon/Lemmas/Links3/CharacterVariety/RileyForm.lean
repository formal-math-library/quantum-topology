/-
The matrices of words in the two meridians in Riley's normal form.
-/
import Canon.Published2.RileyForm
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Words in the two meridians in Riley's normal form

The two matrices of Riley's normal form extend to a homomorphism from the free group on two letters.

## Main definition

* `Published2.RileyForm.wordMatrix μ τ`: the matrix of a word in the two meridians.
-/

open FreeGroup (of)
open scoped MatrixGroups

namespace Published2.RileyForm

variable {R : Type*} [CommRing R]

/-- The matrix of a word in two letters, which stand for the two meridians in Riley's normal form
with the parameters `μ` and `τ`. -/
def wordMatrix (μ : Rˣ) (τ : R) : FreeGroup (Fin 2) →* SL(2, R) :=
  FreeGroup.lift ![firstMeridian μ, secondMeridian μ τ]

/-- The matrix of the first meridian. -/
theorem coe_wordMatrix_zero (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ (of 0) : Matrix (Fin 2) (Fin 2) R) = !![(μ : R), 1; 0, ((μ⁻¹ : Rˣ) : R)] := by
  rw [wordMatrix, FreeGroup.lift_apply_of]
  rfl

/-- The matrix of the second meridian. -/
theorem coe_wordMatrix_one (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ (of 1) : Matrix (Fin 2) (Fin 2) R) = !![(μ : R), 0; τ, ((μ⁻¹ : Rˣ) : R)] := by
  rw [wordMatrix, FreeGroup.lift_apply_of]
  rfl

end Published2.RileyForm
