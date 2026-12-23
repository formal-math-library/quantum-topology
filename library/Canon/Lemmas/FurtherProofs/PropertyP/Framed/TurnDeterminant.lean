/-
The determinant of the turn of self-dual forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SelfDualTurn

/-!
# The determinant of the turn of self-dual forms

The turn of self-dual forms by a matrix has the determinant of the matrix times the squared length
of its first row.

## Main result

* `FurtherProofs.PropertyP.det_selfDualTurn`
-/

open scoped Matrix

namespace FurtherProofs.PropertyP

/-- **The determinant of the turn** which a matrix gives the self-dual forms. -/
theorem det_selfDualTurn (B : Matrix (Fin 4) (Fin 4) ℝ) :
    (selfDualTurn B).det = (B 0 ⬝ᵥ B 0) * B.det := by
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  have e8 : (0 : Fin 3) + 1 = 1 := rfl
  have e9 : (0 : Fin 3) + 2 = 2 := rfl
  rw [Matrix.det_fin_three, Matrix.det_succ_row_zero]
  simp only [selfDualTurn, Matrix.of_apply, minor, e1, e2, e3, e4, e5, e6, e7, e8, e9, dotProduct,
    Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp
  ring

end FurtherProofs.PropertyP
