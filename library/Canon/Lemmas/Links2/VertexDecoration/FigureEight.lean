/-
The decoration of the figure-eight knot complement by vectors.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Mathlib.Analysis.Complex.Norm

/-!
# Vectors and matrices for the figure-eight knot complement

In hyperbolic space the figure-eight knot complement is made of two regular ideal tetrahedra.  This
file gives vectors at their vertices and matrices of determinant one for the face pairings.  All
entries lie in `ℤ[ω]`, `ω` being a primitive sixth root of unity.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Published2.VertexDecoration

/-- The sixth root of unity in the upper half-plane. -/
def omega : ℂ := (1 + (√3 : ℝ) * Complex.I) / 2

/-- The quadratic equation of the sixth root of unity. -/
theorem omega_sq : omega ^ 2 = omega - 1 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (zero_le_three (α := ℝ))
  rw [omega]
  linear_combination (-1 / 4 : ℂ) * h + ((√3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq

/-- The vectors at the vertices of the two tetrahedra. -/
def figureEightVector : Fin 2 → Fin 4 → Fin 2 → ℂ :=
  ![![![1, 0], ![0, omega - 1], ![1, 1], ![omega, 1]],
    ![![1 - omega, 0], ![0, omega], ![-omega, omega], ![-omega, 1]]]

/-- The matrices of the four face pairings. -/
def figureEightMatrix : Fin 4 → SL(2, ℂ) :=
  ![⟨!![1 - omega, omega - 1; 2 * omega - 1, 1 - omega], by
      rw [det_fin_two_of]; linear_combination -omega_sq⟩,
    ⟨!![-omega, 2 * omega - 1; omega, -omega], by
      rw [det_fin_two_of]; linear_combination -omega_sq⟩,
    ⟨!![0, omega - 1; omega, 1 - omega], by
      rw [det_fin_two_of]; linear_combination -omega_sq⟩,
    ⟨!![0, omega - 1; omega, -omega], by
      rw [det_fin_two_of]; linear_combination -omega_sq⟩]

/-- The signs with which the vectors correspond. -/
def figureEightSign : Fin 4 → Fin 4 → ℤˣ :=
  ![![1, 1, 1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]]

/-- The matrix of a face pairing carries the vectors of the first tetrahedron to those of the second
one, up to sign. -/
theorem figureEightMatrix_mulVec (j i : Fin 4) (h : i ≠ j) :
    (figureEightMatrix j).1 *ᵥ figureEightVector 0 i =
      ((figureEightSign j i : ℤ) : ℂ) • figureEightVector 1 (FigureEightKnot.gluingPerm j i) := by
  ext k
  fin_cases j <;> fin_cases i <;> first
    | exact absurd rfl h
    | (fin_cases k <;>
        simp [figureEightMatrix, figureEightVector, figureEightSign, FigureEightKnot.gluingPerm,
          mulVec, dotProduct, Fin.sum_univ_two] <;> first
          | ring1
          | linear_combination omega_sq
          | linear_combination -omega_sq
          | linear_combination 2 * omega_sq)

/-- If a matrix of determinant one carries `v` to `w` up to sign, its inverse carries `w` to `v`
with the same sign. -/
theorem inv_mulVec_eq {A : SL(2, ℂ)} {v w : Fin 2 → ℂ} {s : ℤˣ}
    (h : A.1 *ᵥ v = ((s : ℤ) : ℂ) • w) : (A⁻¹).1 *ᵥ w = ((s : ℤ) : ℂ) • v := by
  have hs : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hA : (A⁻¹).1 * A.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 : w = ((s : ℤ) : ℂ) • (A.1 *ᵥ v) := by rw [h, smul_smul, hs, one_smul]
  rw [h1, mulVec_smul, mulVec_mulVec, hA, one_mulVec]

/-- The vectors at two vertices of a tetrahedron are linearly independent. -/
theorem det_figureEightVector_ne_zero (t : Fin 2) (i j : Fin 4) (h : i ≠ j) :
    (of ![figureEightVector t i, figureEightVector t j]).det ≠ 0 := by
  have h1 : omega ≠ 0 := fun h => by simpa [h] using omega_sq
  have h2 : omega - 1 ≠ 0 := by
    rw [← omega_sq]
    exact pow_ne_zero 2 h1
  have h3 : 1 - omega ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 h2).symm
  have h4 : omega * omega - omega ≠ 0 := by
    rw [← sq, omega_sq]
    norm_num
  rw [det_fin_two]
  intro h0
  fin_cases t <;> fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp [figureEightVector, h1, h2, h3] at h0; done)
    | (simp [figureEightVector] at h0; exact h4 (by linear_combination h0))
    | (simp [figureEightVector] at h0; exact h4 (by linear_combination -h0))

/-- The cross-ratio of the four lines is the sixth root of unity, for both tetrahedra. -/
theorem figureEightVector_shape (t : Fin 2) :
    (of ![figureEightVector t 0, figureEightVector t 2]).det *
          (of ![figureEightVector t 1, figureEightVector t 3]).det /
        ((of ![figureEightVector t 0, figureEightVector t 3]).det *
          (of ![figureEightVector t 1, figureEightVector t 2]).det) = omega := by
  rw [div_eq_iff (mul_ne_zero (det_figureEightVector_ne_zero t 0 3 (by decide))
    (det_figureEightVector_ne_zero t 1 2 (by decide)))]
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  fin_cases t <;> simp [figureEightVector] <;> ring

end Published2.VertexDecoration
