/-
Determinants of frames of space-time and the sign that a pair of equations gives to a plane.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Orientations of planes by pairs of equations

Let `D` be a linear map of `ℝ³ × ℝ` onto `ℝ²`.  A frame `(u, w)` of the kernel of `D` is positive
for `D` when `(u, w, n₁, n₂)` is a positive frame of `ℝ³ × ℝ`, where `D nᵢ` are the unit vectors.
This does not depend on the vectors `nᵢ`, and equations that differ by a linear map of positive
determinant give the same sign.

## Main definitions and results

* `Lasagna.GlTwo.frameDet`, `Lasagna.GlTwo.planeDet`, `Lasagna.GlTwo.pairDet`: determinants in
  `ℝ³ × ℝ`, `ℝ³` and `ℝ²`.
* `Lasagna.GlTwo.frameDet_pos_iff`: change of equations.
-/

open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The coordinates of a vector of space-time, the height last. -/
def stCoord (p : R3 × ℝ) : Fin 4 → ℝ := ![p.1 0, p.1 1, p.1 2, p.2]

/-- The minor of the coordinates `i`, `j` of two vectors of space-time. -/
def minor (u w : R3 × ℝ) (i j : Fin 4) : ℝ :=
  stCoord u i * stCoord w j - stCoord u j * stCoord w i

/-- The determinant of four vectors of space-time, expanded in the minors of the two pairs. -/
def frameDet (u w a b : R3 × ℝ) : ℝ :=
  minor u w 0 1 * minor a b 2 3 - minor u w 0 2 * minor a b 1 3 + minor u w 0 3 * minor a b 1 2 +
    minor u w 1 2 * minor a b 0 3 - minor u w 1 3 * minor a b 0 2 + minor u w 2 3 * minor a b 0 1

/-- The determinant of three vectors of space. -/
def planeDet (v a b : R3) : ℝ :=
  v 0 * (a 1 * b 2 - a 2 * b 1) - v 1 * (a 0 * b 2 - a 2 * b 0) + v 2 * (a 0 * b 1 - a 1 * b 0)

/-- The determinant of two vectors of the plane. -/
def pairDet (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

theorem stCoord_injective : Function.Injective stCoord := by
  intro p q h
  refine Prod.ext ?_ (congrFun h 3)
  ext i
  fin_cases i
  exacts [congrFun h 0, congrFun h 1, congrFun h 2]

theorem stCoord_combination (c : Fin 4 → ℝ) (u w a b : R3 × ℝ) :
    stCoord (c 0 • u + c 1 • w + c 2 • a + c 3 • b) =
      Matrix.vecMul c (Matrix.of ![stCoord u, stCoord w, stCoord a, stCoord b]) := by
  funext i
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply]
  fin_cases i <;> rfl

theorem frameDet_eq_det (u w a b : R3 × ℝ) :
    frameDet u w a b = Matrix.det (Matrix.of ![stCoord u, stCoord w, stCoord a, stCoord b]) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, frameDet, minor]
  ring

/-- The determinant of a frame of space and the vertical vector. -/
theorem frameDet_collar (v a b : R3) (l m l' m' : ℝ) :
    frameDet (l • v, m) (l' • v, m') (a, 0) (b, 0) = (l * m' - l' * m) * planeDet v a b := by
  simp [frameDet, minor, stCoord, planeDet]
  ring

/-- The determinant after a linear change of the first pair. -/
theorem frameDet_change_left (u w a b : R3 × ℝ) (x y z r : ℝ) :
    frameDet (x • u + y • w) (z • u + r • w) a b = (x * r - y * z) * frameDet u w a b := by
  simp [frameDet, minor, stCoord]
  ring

/-- The determinant after a change of the last pair that is triangular over the first. -/
theorem frameDet_change_right (u w a b : R3 × ℝ) (p q p' q' x y z r : ℝ) :
    frameDet u w (p • u + q • w + x • a + y • b) (p' • u + q' • w + z • a + r • b) =
      (x * r - y * z) * frameDet u w a b := by
  simp [frameDet, minor, stCoord]
  ring

section Kernel

variable {D : R3 × ℝ →L[ℝ] ℝ × ℝ} {u w n₁ n₂ : R3 × ℝ}

/-- A frame of the kernel and preimages of the unit vectors form a basis. -/
theorem frameDet_ne_zero (hu : D u = 0) (hw : D w = 0)
    (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0) (h₁ : D n₁ = (1, 0))
    (h₂ : D n₂ = (0, 1)) : frameDet u w n₁ n₂ ≠ 0 := by
  rw [frameDet_eq_det]
  intro h
  obtain ⟨c, hc, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hs : c 0 • u + c 1 • w + c 2 • n₁ + c 3 • n₂ = 0 := by
    apply stCoord_injective
    rw [stCoord_combination, h0]
    funext i
    fin_cases i <;> rfl
  have hD := congrArg D hs
  simp [hu, hw, h₁, h₂] at hD
  obtain ⟨h2, h3⟩ : c 2 = 0 ∧ c 3 = 0 := hD
  rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hs
  obtain ⟨e0, e1⟩ := hli _ _ hs
  exact hc (funext fun i => by fin_cases i <;> assumption)

/-- The kernel is spanned by any frame of it. -/
theorem exists_eq_of_mem_ker (hu : D u = 0) (hw : D w = 0)
    (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0) (h₁ : D n₁ = (1, 0))
    (h₂ : D n₂ = (0, 1)) {z : R3 × ℝ} (hz : D z = 0) : ∃ x y : ℝ, z = x • u + y • w := by
  have hdet := frameDet_ne_zero hu hw hli h₁ h₂
  rw [frameDet_eq_det] at hdet
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![stCoord u, stCoord w, stCoord n₁, stCoord n₂]
  obtain ⟨c, hc⟩ : ∃ c, Matrix.vecMul c M = stCoord z :=
    ⟨Matrix.vecMul (stCoord z) M⁻¹, by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.vecMul_one]⟩
  have hs : z = c 0 • u + c 1 • w + c 2 • n₁ + c 3 • n₂ := by
    apply stCoord_injective
    rw [← hc, stCoord_combination]
  have hD := congrArg D hs
  simp [hz, hu, hw, h₁, h₂, Prod.ext_iff] at hD
  exact ⟨c 0, c 1, by rw [hs, ← hD.1, ← hD.2, zero_smul, zero_smul, add_zero, add_zero]⟩

/-- A vector with a given value is the combination of the preimages plus one of the kernel. -/
theorem exists_eq_of_apply_eq (hu : D u = 0) (hw : D w = 0)
    (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0) (h₁ : D n₁ = (1, 0))
    (h₂ : D n₂ = (0, 1)) (z : R3 × ℝ) :
    ∃ p q : ℝ, z = p • u + q • w + (D z).1 • n₁ + (D z).2 • n₂ := by
  obtain ⟨p, q, h⟩ := exists_eq_of_mem_ker hu hw hli h₁ h₂
    (z := z - (D z).1 • n₁ - (D z).2 • n₂) (by simp [h₁, h₂, Prod.ext_iff])
  exact ⟨p, q, by rw [← h]; abel⟩

/-- **Change of equations.**  A frame of the kernel of `D` is positive with preimages of the unit
vectors exactly when it is positive with any pair that `D` maps to a positive frame. -/
theorem frameDet_pos_iff {a b : R3 × ℝ} (hu : D u = 0) (hw : D w = 0)
    (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0) (h₁ : D n₁ = (1, 0)) (h₂ : D n₂ = (0, 1))
    (hpos : 0 < pairDet (D a) (D b)) :
    0 < frameDet u w n₁ n₂ ↔ 0 < frameDet u w a b := by
  obtain ⟨p, q, e₁⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ a
  obtain ⟨p', q', e₂⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ b
  conv_rhs => rw [e₁, e₂, frameDet_change_right]
  exact (mul_pos_iff_of_pos_left hpos).symm

end Kernel

end Lasagna.GlTwo

end
