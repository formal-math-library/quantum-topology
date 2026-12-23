import Canon.Published2.CuntzFamily
import Mathlib.Algebra.Star.BigOperators

/-!
# Conjugation by a Cuntz family

For a Cuntz family `v` in a star ring the map `x ↦ ∑ i, v i * x * star (v i)` is multiplicative, and
it is intertwined with the identity by the members of the family.
-/

namespace Published2.IsCuntzFamily

variable {ι A : Type*} [Fintype ι] [Semiring A] [StarRing A] {v : ι → A}

theorem star_mul_eq_ite [DecidableEq ι] (hv : IsCuntzFamily v) (i j : ι) :
    star (v i) * v j = if i = j then 1 else 0 := by
  split_ifs with h
  · rw [h, hv.star_mul_self]
  · exact hv.star_mul_of_ne h

/-- `(∑ i, v i * x * star (v i)) * v j = v j * x`. -/
theorem sum_conj_mul_apply (hv : IsCuntzFamily v) (x : A) (j : ι) :
    (∑ i, v i * x * star (v i)) * v j = v j * x := by
  classical
  simp [Finset.sum_mul, mul_assoc, hv.star_mul_eq_ite]

/-- The map `x ↦ ∑ i, v i * x * star (v i)` is multiplicative. -/
theorem sum_conj_mul (hv : IsCuntzFamily v) (x y : A) :
    ∑ i, v i * (x * y) * star (v i) =
      (∑ i, v i * x * star (v i)) * ∑ i, v i * y * star (v i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hv.sum_conj_mul_apply]

theorem sum_conj_star (x : A) :
    ∑ i, v i * star x * star (v i) = star (∑ i, v i * x * star (v i)) := by
  simp [star_sum, mul_assoc]

/-- `star (v j) * (∑ i, v i * x * star (v i)) = x * star (v j)`. -/
theorem star_mul_sum_conj (hv : IsCuntzFamily v) (x : A) (j : ι) :
    star (v j) * (∑ i, v i * x * star (v i)) = x * star (v j) := by
  have h := congrArg star (hv.sum_conj_mul_apply (star x) j)
  rwa [sum_conj_star, star_mul, star_star, star_mul, star_star] at h

end Published2.IsCuntzFamily
