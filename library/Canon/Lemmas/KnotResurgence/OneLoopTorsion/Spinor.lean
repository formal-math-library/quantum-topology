/-
Spinors and the adjoint representation of SL(2, ℂ).
-/
import Canon.Torsion.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spinors and the adjoint representation

A spinor `v : Fin 2 → ℂ` gives the nilpotent vector `sqVec v = v vᵀ J` of `sl(2, ℂ)`, fixed by
the parabolic elements that fix `v`; two spinors give the semisimple vector `hVec b c` with the
lines of `b` and `c` as eigenlines.  Both are written in the coordinates of
`Hyperbolic.adjointMatrixHom`, and both commute with it.

## Main results

* `Hyperbolic.Spinor.det_sqVec`, `Hyperbolic.Spinor.det_sqVec_hVec`: the determinants of the two
  kinds of bases that they form.
* `Hyperbolic.Spinor.hVec_eq`: the coordinates of `hVec` in three nilpotent vectors.
* `Hyperbolic.Spinor.sum_relation`: the relation between four nilpotent vectors.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Hyperbolic.Spinor

/-- The area form on `ℂ²`. -/
def omega (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- The nilpotent vector `v vᵀ J` of a spinor, in the coordinates of the adjoint
representation. -/
def sqVec (v : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![-(v 0) ^ 2, v 0 * v 1, v 1 ^ 2]

/-- The vector with eigenvalue `1` on the line of `b` and `-1` on that of `c`. -/
def hVec (b c : Fin 2 → ℂ) : Fin 3 → ℂ :=
  (omega b c)⁻¹ • ![-(2 * b 0 * c 0), b 0 * c 1 + b 1 * c 0, 2 * b 1 * c 1]

theorem omega_swap (u v : Fin 2 → ℂ) : omega v u = -omega u v := by
  simp only [omega]
  ring

theorem omega_self (u : Fin 2 → ℂ) : omega u u = 0 := by
  simp only [omega]
  ring

/-- The Plücker relation of four spinors. -/
theorem omega_plucker (a b c d : Fin 2 → ℂ) :
    omega a b * omega c d + omega a c * omega d b + omega a d * omega b c = 0 := by
  simp only [omega]
  ring

/-- The area form is invariant under `SL(2, ℂ)`. -/
theorem omega_mulVec (g : SL(2, ℂ)) (u v : Fin 2 → ℂ) :
    omega ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) =
      omega u v := by
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  simp only [omega, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

/-- The nilpotent vector commutes with the adjoint representation. -/
theorem adjoint_sqVec (g : SL(2, ℂ)) (v : Fin 2 → ℂ) :
    Hyperbolic.adjointMatrixHom g *ᵥ sqVec v =
      sqVec ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  ext i
  fin_cases i <;>
    simp [Hyperbolic.adjointMatrixHom, sqVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> ring

/-- The semisimple vector commutes with the adjoint representation. -/
theorem adjoint_hVec (g : SL(2, ℂ)) (b c : Fin 2 → ℂ) :
    Hyperbolic.adjointMatrixHom g *ᵥ hVec b c =
      hVec ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ b) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ c) := by
  rw [hVec, hVec, omega_mulVec, Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp [Hyperbolic.adjointMatrixHom, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> ring

/-- Spinors with equal nilpotent vectors agree up to sign. -/
theorem eq_or_eq_neg_of_sqVec_eq {u v : Fin 2 → ℂ} (h : sqVec u = sqVec v) :
    u = v ∨ u = -v := by
  have h0 : u 0 ^ 2 = v 0 ^ 2 := by simpa [sqVec] using congrFun h 0
  have h1 : u 0 * u 1 = v 0 * v 1 := by simpa [sqVec] using congrFun h 1
  have h2 : u 1 ^ 2 = v 1 ^ 2 := by simpa [sqVec] using congrFun h 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with ha | ha <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with hb | hb
  · exact Or.inl (funext fun i => by fin_cases i <;> simp [ha, hb])
  · rw [ha, hb] at h1
    have hz : v 0 * v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    rcases mul_eq_zero.1 hz with h' | h'
    · exact Or.inr (funext fun i => by fin_cases i <;> simp [ha, hb, h'])
    · exact Or.inl (funext fun i => by fin_cases i <;> simp [ha, hb, h'])
  · rw [ha, hb] at h1
    have hz : v 0 * v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    rcases mul_eq_zero.1 hz with h' | h'
    · exact Or.inl (funext fun i => by fin_cases i <;> simp [ha, hb, h'])
    · exact Or.inr (funext fun i => by fin_cases i <;> simp [ha, hb, h'])
  · exact Or.inr (funext fun i => by fin_cases i <;> simp [ha, hb])

/-- The semisimple vector changes sign when its two lines are exchanged. -/
theorem hVec_swap (b c : Fin 2 → ℂ) : hVec c b = -hVec b c := by
  ext i
  fin_cases i <;> simp [hVec, omega_swap b c, inv_neg] <;> left <;> ring

/-- The semisimple vector depends only on the lines, here up to sign. -/
theorem hVec_neg_left (b c : Fin 2 → ℂ) : hVec (-b) c = hVec b c := by
  have : omega (-b) c = -omega b c := by
    simp only [omega, Pi.neg_apply]
    ring
  ext i
  fin_cases i <;> simp [hVec, this, inv_neg]
  ring

/-- The semisimple vector depends only on the lines, here up to sign. -/
theorem hVec_neg_right (b c : Fin 2 → ℂ) : hVec b (-c) = hVec b c := by
  rw [hVec_swap (-c) b, hVec_neg_left, ← hVec_swap c b]

/-- Three nilpotent vectors have the product of the three areas as determinant. -/
theorem det_sqVec (a b c : Fin 2 → ℂ) :
    (Matrix.of ![sqVec a, sqVec b, sqVec c]).det = omega a b * omega b c * omega c a := by
  simp [Matrix.det_fin_three, sqVec, omega]
  ring

/-- Two nilpotent vectors and the semisimple vector of their lines have the square of the area
as determinant. -/
theorem det_sqVec_hVec {b c : Fin 2 → ℂ} (h : omega b c ≠ 0) :
    (Matrix.of ![sqVec b, sqVec c, hVec b c]).det = omega b c ^ 2 := by
  simp [Matrix.det_fin_three, sqVec, hVec]
  field_simp
  simp only [omega]
  ring

/-- The semisimple vector of two lines in the nilpotent vectors of these and a third one. -/
theorem hVec_eq {a b c : Fin 2 → ℂ} (hbc : omega b c ≠ 0) (hca : omega c a ≠ 0)
    (hab : omega a b ≠ 0) :
    hVec b c = (omega b c / (omega c a * omega a b)) • sqVec a +
      (-(omega c a / (omega b c * omega a b))) • sqVec b +
      (-(omega a b / (omega b c * omega c a))) • sqVec c := by
  ext i
  fin_cases i <;> simp [sqVec, hVec] <;> field_simp <;> simp only [omega] <;> ring

/-- The relation between the nilpotent vectors of four spinors. -/
theorem sum_relation {a b c d : Fin 2 → ℂ} (hab : omega a b ≠ 0) (hac : omega a c ≠ 0)
    (had : omega a d ≠ 0) (hbc : omega b c ≠ 0) (hbd : omega b d ≠ 0) (hcd : omega c d ≠ 0) :
    (omega a b * omega a c * omega a d)⁻¹ • sqVec a +
      (omega b a * omega b c * omega b d)⁻¹ • sqVec b +
      (omega c a * omega c b * omega c d)⁻¹ • sqVec c +
      (omega d a * omega d b * omega d c)⁻¹ • sqVec d = 0 := by
  rw [omega_swap a b, omega_swap a c, omega_swap b c, omega_swap a d, omega_swap b d,
    omega_swap c d]
  ext i
  fin_cases i <;> simp [sqVec] <;> field_simp <;> simp only [omega] <;> ring

end Hyperbolic.Spinor

end
