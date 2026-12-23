import Canon.Graph.TuttePlane
import Canon.Lemmas.Complex.CubeRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The special points of the Tutte plane lie off the hyperbola `(x - 1) (y - 1) = 1`

Each of the eight special points lies on one of the hyperbolas `(x - 1) (y - 1) = q` with
`q = 0, 2, 3, 4`, so none of them lies on the hyperbola with `q = 1`. In particular the points
`(2, 2)` and `(0, 0)` of that hyperbola are not special.
-/

namespace Graph

/-- At a special point `(a, b)` of the Tutte plane the product `(a - 1) * (b - 1)` is not `1`. -/
theorem sub_one_mul_sub_one_ne_one_of_mem_tutteSpecialPoints {p : ℂ × ℂ}
    (h : p ∈ tutteSpecialPoints) : (p.1 - 1) * (p.2 - 1) ≠ 1 := by
  have h3 := Complex.exp_two_pi_I_div_three_pow_three
  have hq := Complex.exp_two_pi_I_div_three_sq_add
  simp only [tutteSpecialPoints, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = w at h h3 hq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h1 : (Complex.I - 1) * (-Complex.I - 1) = 2 := by
      linear_combination (-1 : ℂ) * Complex.I_sq
    show (Complex.I - 1) * (-Complex.I - 1) ≠ 1
    rw [h1]
    norm_num
  · have h1 : (-Complex.I - 1) * (Complex.I - 1) = 2 := by
      linear_combination (-1 : ℂ) * Complex.I_sq
    show (-Complex.I - 1) * (Complex.I - 1) ≠ 1
    rw [h1]
    norm_num
  · have h1 : (w - 1) * (w ^ 2 - 1) = 3 := by linear_combination h3 - hq
    show (w - 1) * (w ^ 2 - 1) ≠ 1
    rw [h1]
    norm_num
  · have h1 : (w ^ 2 - 1) * (w - 1) = 3 := by linear_combination h3 - hq
    show (w ^ 2 - 1) * (w - 1) ≠ 1
    rw [h1]
    norm_num

/-- The point `(2, 2)` is not one of the eight special points. -/
theorem two_two_notMem_tutteSpecialPoints : ((2 : ℂ), (2 : ℂ)) ∉ tutteSpecialPoints := by
  intro h
  exact sub_one_mul_sub_one_ne_one_of_mem_tutteSpecialPoints h (by norm_num)

/-- The origin is not one of the eight special points. -/
theorem zero_zero_notMem_tutteSpecialPoints : ((0 : ℂ), (0 : ℂ)) ∉ tutteSpecialPoints := by
  intro h
  exact sub_one_mul_sub_one_ne_one_of_mem_tutteSpecialPoints h (by norm_num)

end Graph
