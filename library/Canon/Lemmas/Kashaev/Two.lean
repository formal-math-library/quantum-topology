import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Kashaev's R-matrix for `N = 2`: an integer model

For `N = 2` the number `q` is `-1` and all entries of Kashaev's R-matrix and of its inverse
are `0`, `1` or `-1`.  This file holds the two integer matrices, the permutation matrix of the
cyclic shift, and the identities between them that are checked by evaluation: they are inverse
to each other, they satisfy the Yang–Baxter equation, and the open closures of a few braid
words are the expected scalar matrices.
-/

namespace Kashaev

open YangBaxter

/-- The integer matrix with entry `![…] a b c d` in row `(c, d)` and column `(a, b)`: the
images of `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` are `-e₀ ⊗ e₀`,
`e₀ ⊗ e₀ - e₀ ⊗ e₁ - e₁ ⊗ e₁`, `-e₀ ⊗ e₀ - e₁ ⊗ e₀ + e₁ ⊗ e₁` and `-e₁ ⊗ e₁`. -/
def rTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  fun cd ab => ![![![![-1, 0], ![0, 0]], ![![1, -1], ![0, -1]]],
    ![![![-1, 0], ![-1, 1]], ![![0, 0], ![0, -1]]]] ab.1 ab.2 cd.1 cd.2

/-- The inverse of `rTwo`: the images of `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` are
`-e₀ ⊗ e₀`, `-e₀ ⊗ e₀ - e₀ ⊗ e₁ + e₁ ⊗ e₁`, `e₀ ⊗ e₀ - e₁ ⊗ e₀ - e₁ ⊗ e₁` and `-e₁ ⊗ e₁`. -/
def rTwoInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  fun cd ab => ![![![![-1, 0], ![0, 0]], ![![-1, -1], ![0, 1]]],
    ![![![1, 0], ![-1, -1]], ![![0, 0], ![0, -1]]]] ab.1 ab.2 cd.1 cd.2

/-- The permutation matrix of the transposition of `e₀` and `e₁`. -/
def shiftTwo : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + 1) % 2 then 1 else 0

theorem rTwo_mul_rTwoInv : rTwo * rTwoInv = 1 := by decide

/-- The Yang–Baxter equation for `rTwo`, entry by entry. -/
theorem rTwo_yangBaxter (a b c d e f : Fin 2) :
    ∑ x, ∑ y, ∑ z, rTwo (d, e) (x, z) * rTwo (z, f) (y, c) * rTwo (x, y) (a, b) =
      ∑ x, ∑ y, ∑ z, rTwo (e, f) (x, z) * rTwo (d, x) (a, y) * rTwo (y, z) (b, c) := by
  revert a b c d e f
  decide

/-- The partial trace of `rTwoInv (1 ⊗ shiftTwo)` over the second factor is `-1`. -/
theorem sum_rTwoInv_mul_shiftTwo (i k : Fin 2) :
    ∑ j, ∑ j', rTwoInv (i, j) (k, j') * shiftTwo j' j = if i = k then -1 else 0 := by
  revert i k
  decide

theorem oneTangle_rTwo_neg_kink :
    oneTangle rTwo rTwoInv shiftTwo 2 [(0, false)] = Matrix.diagonal fun _ => -1 := by decide

theorem oneTangle_rTwo_trefoil :
    oneTangle rTwo rTwoInv shiftTwo 2 [(0, true), (0, true), (0, true)] =
      Matrix.diagonal fun _ => 3 := by decide

theorem oneTangle_rTwo_trefoil_mirror :
    oneTangle rTwo rTwoInv shiftTwo 2 [(0, false), (0, false), (0, false)] =
      Matrix.diagonal fun _ => -3 := by decide

theorem oneTangle_rTwo_figureEight :
    oneTangle rTwo rTwoInv shiftTwo 3 [(0, true), (1, false), (0, true), (1, false)] =
      Matrix.diagonal fun _ => -5 := by decide

theorem oneTangle_rTwo_three_unknot :
    oneTangle rTwo rTwoInv shiftTwo 3 [(0, true), (1, true)] = 1 := by decide

/-- The braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` for the operators built from `rTwo`. -/
theorem wordMatrix_rTwo_braid :
    wordMatrix rTwo rTwoInv 3 [(0, true), (1, true), (0, true)] =
      wordMatrix rTwo rTwoInv 3 [(1, true), (0, true), (1, true)] := by decide

theorem exp_pi_mul_I_div_two : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  have : (Real.pi : ℂ) * Complex.I / 2 = (Real.pi / 2 : ℝ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp

end Kashaev
