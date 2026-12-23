/-
A Lie algebra as a purely even Lie superalgebra.
-/
import Canon.LieSuper.Basic
import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.Algebra.Lie.Basic

/-!
# Lie algebras as purely even Lie superalgebras

* `Published3.PurelyEven.ofLie R L`: the Lie superalgebra with even part `L` and odd part zero.
-/

namespace Published3.PurelyEven

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra as a Lie superalgebra with odd part zero. -/
def ofLie : LieSuperalgebraB R L where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := LinearMap.mk₂ R (fun x y => ⁅x, y⁆) add_lie (fun c x y => smul_lie c x y) lie_add
    fun c x y => lie_smul c x y
  bracket_mem := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  bracket_skew := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  jacobi := by
    intro i j k x y z hx hy hz
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp_all
    rw [add_right_comm]
    exact lie_jacobi x y z

/-- The odd part of a Lie algebra is zero. -/
theorem ofLie_part_one : (ofLie R L).part 1 = ⊥ := by
  simp [ofLie]

end Published3.PurelyEven
