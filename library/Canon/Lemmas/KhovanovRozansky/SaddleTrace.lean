/-
The trace after the saddle that splits a circle off an arc.
-/
import Canon.KhovanovRozansky.Saddle
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The trace after the saddle that splits a circle off an arc

When `x₁ = x₂ = y`, the two arcs `x₄ → y → x₃` of `N₀` are one arc from `b = x₄` to `a = x₃`, and
the saddle splits the circle at `y` off it. The arc maps to the pair of arcs by `1 ↦ ∅ + g a₁a₂`
and `α ↦ a₁ + a₂`, with `g` the sum of the monomials of degree `n - 1` in `a`, `b`, `y`. The trace
of the circle reads off the coefficient of `yⁿ⁻¹`. With it, `ε η` is `n + 1` times the identity of
the arc, which is why `ζ = ± 1 / (n + 1)` makes it `± Id`.

## Main results

* `KhovanovRozansky.splitInclusion_chainMap`: the inclusion of the arc commutes with the
  differentials.
* `KhovanovRozansky.coeff_saddle_splitInclusion`: the coefficients read by the trace after the
  saddle are `n + 1` and `-(n + 1)`, the sign being the one of passing `b₂`.
-/

open MvPolynomial

namespace KhovanovRozansky

/-- The substitution `x₁ = x₂ = y`, `x₃ = a`, `x₄ = b` into polynomials in `y` over `ℚ[a, b]`. -/
noncomputable def splitMarks :
    MvPolynomial (Fin 4) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  aeval ![Polynomial.X, Polynomial.X, Polynomial.C (X 0), Polynomial.C (X 1)]

/-- The value of the substitution on a mark. -/
@[simp]
theorem splitMarks_X (i : Fin 4) : splitMarks (X i) =
    ![Polynomial.X, Polynomial.X, Polynomial.C (X 0), Polynomial.C (X 1)] i :=
  aeval_X _ i

/-- With `x₁ = x₂ = y`, `1 ↦ ∅ + g a₁a₂` and `α ↦ a₁ + a₂` carry the factorization of the arc
from `b` to `a`, with differentials `π` and `a - b`, into that of the two arcs. -/
theorem splitInclusion_chainMap (n : ℕ) (y a b : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    let P := resolutionZeroMatrices n y a y b
    let g := tripleGeomSum n a b y
    P.1.mulVec ![1, g] = arcPoly n a b • ![1, 1] ∧ P.2.mulVec ![1, 1] = (a - b) • ![1, g] := by
  intro P g
  have h₁ : arcPoly n y b + (a - y) * g = arcPoly n a b := by
    linear_combination (a - y) * tripleGeomSum_swap_left n a b y
      + sub_mul_tripleGeomSum_right n b a y + arcPoly_comm n y b + arcPoly_comm n b a
  have h₂ : arcPoly n a y + (b - y) * g = arcPoly n a b := by
    linear_combination sub_mul_tripleGeomSum_right n a b y
  have h₃ : arcPoly n a y - arcPoly n y b = (a - b) * g := by
    linear_combination -(sub_mul_tripleGeomSum_left n a b y) - arcPoly_comm n y b
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i
  · simpa [P, resolutionZeroMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₁
  · simpa [P, resolutionZeroMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₂
  · simp [P, resolutionZeroMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [P, resolutionZeroMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg] using h₃

section coeff

variable {R : Type*} [CommRing R]

/-- The coefficient of `yⁿ⁻¹` in the sum of the monomials of degree `n - 1` in `y`, `y`, `c` is
`n`. -/
theorem coeff_tripleGeomSum_twice (n : ℕ) (c : R) :
    (tripleGeomSum n Polynomial.X Polynomial.X (Polynomial.C c)).coeff (n - 1) = n := by
  unfold tripleGeomSum
  simp_rw [← pow_add, ← Polynomial.C_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_eq_single (n - 1 - i)
    (fun j hj hne => ?_) (fun h => ?_)]
  · rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_one]
    have := Finset.mem_range.mp hi
    rw [if_pos (by omega), Nat.sub_self, pow_zero, one_mul]
  · have := Finset.mem_range.mp hi
    rw [if_neg (by omega), zero_mul]
  · exact absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) h

/-- The coefficient of `yⁿ⁻¹` in the sum of the monomials of degree `n - 1` in `y`, `c`, `d` is
`1` for `n ≥ 1`. -/
theorem coeff_tripleGeomSum_once (n : ℕ) (hn : 1 ≤ n) (c d : R) :
    (tripleGeomSum n Polynomial.X (Polynomial.C c) (Polynomial.C d)).coeff (n - 1) = 1 := by
  unfold tripleGeomSum
  simp_rw [← Polynomial.C_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (n - 1) (fun i _ hne => Finset.sum_eq_zero fun j _ => by
      rw [if_neg (Ne.symm hne), zero_mul, zero_mul])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    show n - (n - 1) = 1 by omega, Finset.sum_range_one]
  simp

end coeff

/-- The saddle at `r = 0` on the image of the arc: the coefficient of `yⁿ⁻¹` at `b₁` of the image
of `1` is `n + 1`, and at `b₁b₂` of that of `α` it is `-(n + 1)`. -/
theorem coeff_saddle_splitInclusion (n : ℕ) (hn : 1 ≤ n) :
    let g := tripleGeomSum n (Polynomial.C (X 0)) (Polynomial.C (X 1))
      (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℚ))
    (((saddleMatrices n 0).1.map splitMarks).mulVec ![1, g] 0).coeff (n - 1) =
        (n : MvPolynomial (Fin 2) ℚ) + 1 ∧
      (((saddleMatrices n 0).2.map splitMarks).mulVec ![1, 1] 1).coeff (n - 1) =
        -((n : MvPolynomial (Fin 2) ℚ) + 1) := by
  intro g
  have hg : g.coeff (n - 1) = 1 := by
    simp only [g]
    rw [tripleGeomSum_swap_right, tripleGeomSum_swap_left, coeff_tripleGeomSum_once n hn]
  have he : ∀ i j k : Fin 4, splitMarks (saddlePoly n (X i) (X j) (X k)) =
      Polynomial.C (C (1 / 2)) *
        tripleGeomSum n (splitMarks (X i)) (splitMarks (X j)) (splitMarks (X k)) := by
    intro i j k
    simp [saddlePoly, tripleGeomSum, splitMarks, map_sum, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
  have half : ∀ x : MvPolynomial (Fin 2) ℚ, C 2⁻¹ * x + C 2⁻¹ * x = x := fun x => by
    have h := two_mul_C_half (ι := Fin 2)
    rw [one_div] at h
    linear_combination x * h
  refine ⟨?_, ?_⟩
  · simp [saddleMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he,
      coeff_tripleGeomSum_twice, hg, half]
  · simp [saddleMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he,
      coeff_tripleGeomSum_twice, coeff_tripleGeomSum_once n hn]
    linear_combination -half (n : MvPolynomial (Fin 2) ℚ) - half 1

end KhovanovRozansky
