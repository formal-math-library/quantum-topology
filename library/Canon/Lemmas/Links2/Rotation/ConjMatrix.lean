/-
The matrix of the conjugation of imaginary quaternions by a quaternion.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Conjugation of imaginary quaternions

The map `q ↦ p q p̄` keeps the space of the imaginary quaternions `x i + y j + z k`. Its matrix is
multiplicative in `p`, and it is orthogonal with determinant one for a unit quaternion `p`.

## Main definitions

* `Published2.Rotation.imaginary x`: the imaginary quaternion with coordinates `x`.
* `Published2.Rotation.conjMatrix p`: the matrix of `q ↦ p q p̄`.
-/

open scoped Quaternion

noncomputable section

namespace Published2.Rotation

/-- The imaginary quaternion `x 0 i + x 1 j + x 2 k`. -/
def imaginary (x : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨0, x 0, x 1, x 2⟩

/-- The coordinates of the imaginary part of a quaternion. -/
def coordinates (q : ℍ[ℝ]) : Fin 3 → ℝ :=
  ![q.imI, q.imJ, q.imK]

/-- The matrix of `q ↦ p q p̄` on the imaginary quaternions, in the basis `i`, `j`, `k`. -/
def conjMatrix (p : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun r c => coordinates (p * imaginary (Pi.single c 1) * star p) r

@[simp] theorem re_imaginary (x : Fin 3 → ℝ) : (imaginary x).re = 0 := rfl
@[simp] theorem imI_imaginary (x : Fin 3 → ℝ) : (imaginary x).imI = x 0 := rfl
@[simp] theorem imJ_imaginary (x : Fin 3 → ℝ) : (imaginary x).imJ = x 1 := rfl
@[simp] theorem imK_imaginary (x : Fin 3 → ℝ) : (imaginary x).imK = x 2 := rfl

theorem coordinates_imaginary (x : Fin 3 → ℝ) : coordinates (imaginary x) = x := by
  ext r
  fin_cases r <;> rfl

theorem imaginary_injective : Function.Injective imaginary :=
  Function.LeftInverse.injective coordinates_imaginary

theorem imaginary_coordinates {q : ℍ[ℝ]} (h : q.re = 0) : imaginary (coordinates q) = q :=
  QuaternionAlgebra.ext h.symm rfl rfl rfl

/-- A matrix acts on vectors as the conjugation on imaginary quaternions. -/
theorem imaginary_conjMatrix_mulVec (p : ℍ[ℝ]) (x : Fin 3 → ℝ) :
    imaginary ((conjMatrix p).mulVec x) = p * imaginary x * star p := by
  ext <;>
    simp [conjMatrix, coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem conjMatrix_one : conjMatrix 1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [conjMatrix, coordinates]

theorem conjMatrix_mul (p q : ℍ[ℝ]) : conjMatrix (p * q) = conjMatrix p * conjMatrix q := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [conjMatrix, coordinates, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conjMatrix_mul_transpose (p : ℍ[ℝ]) :
    conjMatrix p * (conjMatrix p).transpose = (Quaternion.normSq p ^ 2) • (1 : Matrix _ _ ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [conjMatrix, coordinates, Matrix.mul_apply, Fin.sum_univ_three,
      Quaternion.normSq_def'] <;> ring

theorem det_conjMatrix (p : ℍ[ℝ]) : (conjMatrix p).det = Quaternion.normSq p ^ 3 := by
  simp [Matrix.det_fin_three, conjMatrix, coordinates, Quaternion.normSq_def']
  ring

/-- The matrix of a unit quaternion is a rotation. -/
theorem conjMatrix_mem {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    conjMatrix p ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · simpa [h] using conjMatrix_mul_transpose p
  · simpa [h] using det_conjMatrix p

end Published2.Rotation
