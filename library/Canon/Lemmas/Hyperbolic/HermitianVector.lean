/-
Vectors of Minkowski space as Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.SheetVector

/-!
# Hermitian matrices and Minkowski space

A vector of Minkowski space is a Hermitian matrix whose determinant is its square, and `SL(2, ℂ)`
acts on the points of hyperbolic space by congruence.

## Main result

* `Hyperbolic.Turnover.herm_sheetVector_smul`: the action of `SL(2, ℂ)`.
-/

open Matrix Complex UpperHalfSpace
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Hyperbolic.Turnover

open Hyperbolic.UpperHalfSpace

/-- The Hermitian matrix of a vector of Minkowski space. -/
def herm (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 + x 3 : ℂ), x 1 + I * x 2; x 1 - I * x 2, x 0 - x 3]

/-- The determinant is the square. -/
theorem det_herm (x : Fin 4 → ℝ) : (herm x).det = (minkowskiPairing x x : ℂ) := by
  rw [herm, det_fin_two_of, minkowskiPairing]
  push_cast
  linear_combination (x 2 : ℂ) ^ 2 * I_sq

/-- Hermitian matrices determine their vectors. -/
theorem herm_injective : Function.Injective herm := fun x y h => by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [herm, Complex.ext_iff] at h00 h11 h01
  funext i
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · exact h01.1
  · exact h01.2
  · simp only [Fin.reduceFinMk]; linarith

/-- The matrix of a point, in its coordinates. -/
theorem herm_sheetVector (X : UpperHalfSpace) :
    herm (sheetVector X) =
      !![((normSq X.z + X.t ^ 2 : ℝ) : ℂ) / X.t, X.z / X.t; conj X.z / X.t, 1 / X.t] := by
  have ht : (X.t : ℂ) ≠ 0 := by exact_mod_cast X.t_pos.ne'
  have h : sheetVector X = ![(X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 + 1) / (2 * X.t), X.z.re / X.t,
      X.z.im / X.t, (X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 - 1) / (2 * X.t)] := rfl
  rw [h, herm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.normSq_apply]
  · field_simp; ring
  · field_simp
    linear_combination Complex.re_add_im X.z
  · field_simp
    apply Complex.ext <;> simp
  · field_simp; ring

/-- **Equivariance**: the action of `SL(2, ℂ)` is congruence. -/
theorem herm_sheetVector_smul (g : SL(2, ℂ)) (X : UpperHalfSpace) :
    herm (sheetVector (g • X)) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * herm (sheetVector X) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := HalfSpaceAux.det_entries g
  have hdet' := congrArg conj hdet
  simp only [map_sub, map_mul, map_one] at hdet'
  have hNpos := denom_pos g X
  rw [herm_sheetVector, herm_sheetVector, smul_t, smul_z]
  have hNc : ((denom g X : ℝ) : ℂ) = (g 1 0 * X.z + g 1 1) * conj (g 1 0 * X.z + g 1 1) +
      g 1 0 * conj (g 1 0) * (X.t : ℂ) ^ 2 := by
    simp only [denom, mul_conj]
    push_cast
    ring
  have ht : (X.t : ℂ) ≠ 0 := by exact_mod_cast X.t_pos.ne'
  have hN : ((denom g X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ← mul_conj] <;>
    field_simp <;>
    (try rw [hNc]) <;>
    (try simp only [map_add, map_mul])
  · linear_combination ((X.t : ℂ) ^ 2 * conj (g 0 0) * conj (g 1 1) -
      (X.t : ℂ) ^ 2 * conj (g 0 1) * conj (g 1 0)) * (-1) * hdet + (X.t : ℂ) ^ 2 * (-1) * hdet'
  · ring
  · ring
  · ring

end Hyperbolic.Turnover
