import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The basis `(1, 1)`, `(0, 1)` of the algebra of functions on two points

The structure constants of this basis of the algebra `ℂ × ℂ` are computed: they are conjugated
to diagonal matrices by the matrix with rows `(1, 1)` and `(0, 1)`, which is not symmetric.
-/

namespace Module.Basis

open Matrix

/-- The linear automorphism `y ↦ (y 0, y 1 - y 0)` of the plane. -/
def planeShearEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun y := ![y 0, y 1 - y 0]
  invFun x := ![x 0, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  map_smul' c x := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

/-- The basis `(1, 1)`, `(0, 1)` of the algebra of functions on two points. -/
noncomputable def planeShear : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  Module.Basis.ofEquivFun planeShearEquiv

/-- The first vector of the basis `planeShear` is `(1, 1)`. -/
theorem planeShear_zero : planeShear 0 = ![1, 1] := by
  rw [planeShear, Module.Basis.coe_ofEquivFun]
  ext i
  fin_cases i <;> simp [planeShearEquiv]

/-- The second vector of the basis `planeShear` is `(0, 1)`. -/
theorem planeShear_one : planeShear 1 = ![0, 1] := by
  rw [planeShear, Module.Basis.coe_ofEquivFun]
  ext i
  fin_cases i <;> simp [planeShearEquiv]

/-- The coordinates of a vector `x` in the basis `planeShear` are `x 0` and `x 1 - x 0`. -/
theorem planeShear_repr (x : Fin 2 → ℂ) (k : Fin 2) :
    planeShear.repr x k = ![x 0, x 1 - x 0] k := by
  rw [planeShear, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- The inverse of the matrix with rows `(1, 1)` and `(0, 1)`. -/
theorem inv_shearMatrix :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -1; 0, 1] :=
  Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The inverse of the matrix with rows `(1, -1)` and `(0, 1)`. -/
theorem inv_shearMatrix_neg :
    (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, 1; 0, 1] :=
  Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The structure constants of the basis `(1, 1)`, `(0, 1)` are conjugated to the diagonal
matrices of the values of the basis. -/
theorem planeShear_repr_mul (i j k : Fin 2) :
    planeShear.repr (planeShear i * planeShear j) k =
      ∑ n, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i n *
        (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) n j *
        (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) n k := by
  rw [planeShear_repr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [planeShear_zero, planeShear_one, Fin.sum_univ_two]

end Module.Basis
