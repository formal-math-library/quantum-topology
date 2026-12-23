/-
Values of Möbius transformations that are given by their matrices.
-/
import Canon.Hyperbolic.CuspCompactification

/-!
# Values of Möbius transformations

The action of a matrix with the entries `a`, `b`, `c`, `d` on the points at infinity of hyperbolic
3-space, computed without a division.
-/

namespace Published2.IdealTetrahedron

open Hyperbolic
open scoped MatrixGroups OnePoint

variable {g : SL(2, ℂ)} {a b c d : ℂ} (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d])

include hg

/-- The value at a point that does not go to `∞`. -/
theorem moebius_coe {x y : ℂ} (h : c * x + d ≠ 0) (h' : a * x + b = y * (c * x + d)) :
    moebiusAtInfinity g (x : OnePoint ℂ) = (y : OnePoint ℂ) := by
  have h1 : Matrix.SpecialLinearGroup.toGL g = (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) := hg
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite, h1, if_neg (by exact h)]
  exact congrArg _ ((div_eq_iff h).2 h')

/-- A matrix that fixes `∞`. -/
theorem moebius_infty_eq_infty (h : c = 0) : moebiusAtInfinity g ∞ = ∞ := by
  have h1 : Matrix.SpecialLinearGroup.toGL g = (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) := hg
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h1, if_pos (by exact h)]

end Published2.IdealTetrahedron
