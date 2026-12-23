/-
Extension of scalars of a linear map given by a matrix.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Extension of scalars of matrices

For an algebra `S` over `R` the identification of `S ⊗ (ι → R)` with `ι → S` turns the extension
of the map of a matrix over `R` into the map of its image over `S`.

## Main results

* `MatrixBaseChange.piScalarRight_baseChange_vecMulLinear`: the compatibility.
-/

open scoped TensorProduct

namespace MatrixBaseChange

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] {ι κ : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Extending the scalars of the map of a matrix gives the map of the image of the matrix. -/
theorem piScalarRight_baseChange_vecMulLinear (M : Matrix ι κ R) (x : S ⊗[R] (ι → R)) :
    TensorProduct.piScalarRight R S S κ (M.vecMulLinear.baseChange S x) =
      (M.map (algebraMap R S)).vecMulLinear (TensorProduct.piScalarRight R S S ι x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s f =>
    funext k
    simp only [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Matrix.map_apply, Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  | add x y hx hy => simp only [map_add, hx, hy]

end MatrixBaseChange
