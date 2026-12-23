/-
The tetrahedron index is the coefficient of an infinite product.
-/
import Canon.Lemmas.Checks.TetrahedronProduct

/-!
# The generating function of the tetrahedron index

The sum `∑ e, I(m, e) ζ ^ e` of the tetrahedron indices is the product over `r ≥ 0` of
`(1 - q ^ (r + 1 - m / 2) ζ⁻¹) / (1 - q ^ (r - m / 2) ζ)`, as Dimofte, Gaiotto and Gukov define it.

## Main results

* `ThreeDIndex.forall_coeff_eq_tetrahedronIndex_iff`
-/

open Finset HahnSeries

namespace ThreeDIndex

/-- **The product formula for the tetrahedron index.**  A series `x` in `t = q ^ (1 / 2)` over the
series in `ζ` is `∑ e, I(m, e) ζ ^ e` exactly when it is the infinite product of Dimofte, Gaiotto
and Gukov: multiplied by a long enough part of the denominator, it has in each degree the
coefficient of the numerator. -/
theorem forall_coeff_eq_tetrahedronIndex_iff (m : ℤ) (x : LaurentSeries (LaurentSeries ℤ)) :
    (∀ d e, (x.coeff d).coeff e = (tetrahedronIndex m e).coeff d) ↔
      ∀ d, ∀ᶠ N in Filter.atTop,
        (x * ∏ r ∈ range N, (1 - single (2 * r - m : ℤ) (single (1 : ℤ) (1 : ℤ)))).coeff d =
          (∏ r ∈ range N, (1 - single (2 * r + 2 - m : ℤ) (single (-1 : ℤ) (1 : ℤ)))).coeff d := by
  refine Iff.trans ?_ Checks.TetrahedronProduct.eq_fugacityIndex_iff
  rw [HahnSeries.ext_iff, funext_iff]
  refine forall_congr' fun d => ?_
  rw [HahnSeries.ext_iff, funext_iff]
  exact forall_congr' fun e => by rw [Checks.TetrahedronProduct.coeff_fugacityIndex]

end ThreeDIndex
