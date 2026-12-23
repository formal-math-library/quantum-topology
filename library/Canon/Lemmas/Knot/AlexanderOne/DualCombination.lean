/-
The combination of tori and spheres that gives algebraically dual spheres.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module

/-!
# Dual spheres from a unit Alexander matrix

In the complement of a pushed-in Seifert surface there are, over a basis `(a, b)` of the surface,
two families of spheres.  With `u = 1 - t`, an Alexander matrix `M` and a matrix `V` of linking
numbers, their equivariant intersections are `0` on the first family, `u M` between the families
and `-(ū V + u Vᴴ)` on the second, and the discs bounded by the `a` meet them in `0` and `M`.
If `M` is invertible, some combination of the spheres is dual to the discs and has vanishing
intersection form.  No symmetry or parity of `V` is needed.
-/

open scoped Matrix

namespace Knot.AlexanderOne

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- With invertible `M` and any `V`, there are coefficients `Y`, `X` for the two families of
spheres whose combination pairs to `1` with the discs and to `0` with itself. -/
theorem exists_dual_isotropic_combination {M : Matrix n n R} (hM : IsUnit M.det) (u : R)
    (V : Matrix n n R) :
    ∃ Y X : Matrix n n R,
      Matrix.fromCols (0 : Matrix n n R) M * (Matrix.fromCols Y X)ᴴ = 1 ∧
        Matrix.fromCols Y X *
            Matrix.fromBlocks 0 (u • M) (star u • Mᴴ) (-(star u • V + u • Vᴴ)) *
          (Matrix.fromCols Y X)ᴴ = 0 := by
  set X : Matrix n n R := M⁻¹ᴴ with hX
  have hMX : M * Xᴴ = 1 := by simp [hX, Matrix.mul_nonsing_inv _ hM]
  have hXM : X * Mᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hMX
  refine ⟨X * Vᴴ * Xᴴ, X, ?_, ?_⟩
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp [hMX]
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_zero,
      zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, hMX, Matrix.mul_one]
    rw [← Matrix.mul_assoc X Mᴴ, hXM, Matrix.one_mul]
    module

end Knot.AlexanderOne
