import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Clifford
import Canon.Published2.Spinor.DiracRepresentation

/-!
# The spins of the Lorentzian space act on Dirac spinors

In the spin lifts of hyperbolic isometries a matrix `M` of `SL(2, ℂ)` is the block diagonal matrix
of `M` and its complex conjugate.  In the Dirac representation the second block is the inverse of
the conjugate transpose of `M`.  A constant change of basis of the second half carries one into the
other, for every `M`.

## Main result

* `Published2.Links.Spinor.diracRepresentation_eq`: the two representations are conjugate.
-/

open FiniteTypeFoundations.SpinLift Matrix

open scoped MatrixGroups

namespace Published2.Links.Spinor

/-- The basis of the Dirac spinors in which the second Weyl spinor is the complex conjugate of the
first: the skew form on `ℂ²` identifies it with the dual of the conjugate. -/
def conjugateBasis : Clˣ where
  val := fromBlocks 1 0 0 !![0, 1; -1, 0]
  inv := fromBlocks 1 0 0 !![0, -1; 1, 0]
  val_inv := by
    have h : (!![0, 1; -1, 0] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp [fromBlocks_multiply, h]
  inv_val := by
    have h : (!![0, -1; 1, 0] * !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp [fromBlocks_multiply, h]

/-- The Dirac representation of `SL(2, ℂ)` is the block diagonal representation `diag` of the spin
lifts, up to the constant change of basis `conjugateBasis`. -/
theorem diracRepresentation_eq (M : SL(2, ℂ)) :
    Published2.Spinor.diracRepresentation M =
      conjugateBasis * diag M * (conjugateBasis⁻¹ : Clˣ) := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  have h : (M⁻¹).1ᴴ * !![0, 1; -1, 0] = !![0, 1; -1, 0] * M.1.map (starRingEnd ℂ) := by
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  change fromBlocks _ 0 0 _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
  rw [fromBlocks_multiply, fromBlocks_multiply, h]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]

end Published2.Links.Spinor
