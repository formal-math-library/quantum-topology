/-
The carry 3-cocycle of the group with three elements, with values in the circle.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# The carry cocycle of the group with three elements

* `groupCohomology.cubeRoot`: the third root of unity `exp (2πi/3)` in the circle. Its cube is
  `1` and it is neither `1` nor its own inverse.
* `groupCohomology.carryCocycleB`: the 3-cocycle on the group with three elements, with values
  in the circle, whose value at `(a, b, c)` is the `a`-th power of `cubeRoot` when the sum of
  the representatives of `b` and `c` among `0`, `1`, `2` is at least three, and `1` otherwise.
  Its class generates `H³(ℤ/3; 𝕋)`, and it is not cohomologous to its inverse.
-/

namespace groupCohomology

/-- The third root of unity `exp (2πi/3)` in the circle. -/
noncomputable def cubeRoot : Circle := Circle.exp (2 * Real.pi / 3)

theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  rw [cubeRoot, ← Circle.exp_nsmul, nsmul_eq_mul]
  have h : ((3 : ℕ) : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi := by
    push_cast
    ring
  rw [h, Circle.exp_two_pi]

theorem cubeRoot_ne_one : cubeRoot ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h1 : (1 : ℝ) = 3 * n := by
    have hpi := Real.pi_pos
    have h2 : 2 * Real.pi * 1 = 2 * Real.pi * (3 * n) := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  have h3 : (1 : ℤ) = 3 * n := by exact_mod_cast h1
  omega

/-- The third root of unity `cubeRoot` is not its own inverse. -/
theorem cubeRoot_ne_inv : cubeRoot ≠ cubeRoot⁻¹ := by
  intro h
  apply cubeRoot_ne_one
  have h1 : cubeRoot * cubeRoot = 1 := by
    nth_rewrite 2 [h]
    exact mul_inv_cancel _
  have h2 := cubeRoot_pow_three
  rw [pow_succ, pow_two, h1, one_mul] at h2
  exact h2

/-- The 3-cocycle on the group with three elements with values in the circle whose value at
`(a, b, c)` is the `a`-th power of `cubeRoot` when the sum of the representatives of `b` and
`c` among `0`, `1`, `2` is at least three, and `1` otherwise. -/
noncomputable def carryCocycleB (a b c : Multiplicative (ZMod 3)) : Circle :=
  cubeRoot ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3))

theorem isMulCocycle₃_carryCocycle : IsMulCocycle₃B carryCocycleB := by
  intro a b c d
  simp only [carryCocycleB, ← pow_add]
  rw [pow_eq_pow_mod _ cubeRoot_pow_three,
    pow_eq_pow_mod (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) + _ + _)
      cubeRoot_pow_three]
  congr 1
  revert a b c d
  decide

/-- The product of the four values of the carry cocycle that enter the twist of the object of
degree `y` whose tensor cube is the unit object: it is `1` at the identity and `cubeRoot` at
the two other elements. -/
theorem carryCocycle_cube (y : Multiplicative (ZMod 3)) :
    carryCocycleB y 1 1 * carryCocycleB y (y * y) y * carryCocycleB y y y * carryCocycleB 1 1 y =
      if y = 1 then 1 else cubeRoot := by
  have key : ∀ y : Multiplicative (ZMod 3),
      (y.toAdd.val * (((1 : Multiplicative (ZMod 3)).toAdd.val +
          (1 : Multiplicative (ZMod 3)).toAdd.val) / 3) +
        y.toAdd.val * (((y * y).toAdd.val + y.toAdd.val) / 3) +
        y.toAdd.val * ((y.toAdd.val + y.toAdd.val) / 3) +
        (1 : Multiplicative (ZMod 3)).toAdd.val *
          (((1 : Multiplicative (ZMod 3)).toAdd.val + y.toAdd.val) / 3)) % 3 =
        if y = 1 then 0 else 1 := by
    decide
  simp only [carryCocycleB, ← pow_add]
  rw [pow_eq_pow_mod _ cubeRoot_pow_three, key]
  split_ifs <;> simp

end groupCohomology
