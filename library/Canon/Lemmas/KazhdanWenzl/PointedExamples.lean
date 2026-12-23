import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Two pointed braided categories used as test objects

Both are instances of `TensorCat.Pointed`, the braided category of graded lines of a
bicharacter, in which every morphism is a scalar.

* `TubaWenzl.powBicharacter`: the bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ` with values in
  `ℚ`. Its braiding is not symmetric: the braiding of the line of degree `1` with itself is
  the scalar `2`, and the inverse braiding is the scalar `1 / 2`.
* `TubaWenzl.signBicharacter`: the sign bicharacter on `ℤ / 2` with values in `ℤ / 3`. Its
  category consists of the two simple super vector spaces; the odd line is its own dual.
-/

namespace TubaWenzl

open CategoryTheory TensorCat

/-- The unit `2` of `ℚ`. -/
def twoUnit : ℚˣ := Units.mk0 2 (by norm_num)

theorem twoUnit_val : (twoUnit : ℚ) = 2 := rfl

/-- The bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ` with values in `ℚ`. -/
def powBicharacter : Bicharacter ℤ ℚ where
  toFun m n := twoUnit ^ (m * n)
  map_add_left m n l := by rw [add_mul, zpow_add]
  map_add_right m n l := by rw [mul_add, zpow_add]

/-- The value of the bicharacter on the pair `(1, 1)` is `2`. -/
theorem powBicharacter_one_one : (powBicharacter.toFun 1 1 : ℚ) = 2 := by
  simp [powBicharacter, twoUnit]

/-- The line of degree `n` in the pointed category of `powBicharacter`. -/
def line (n : ℤ) : Pointed powBicharacter := ⟨n⟩

theorem line_deg (n : ℤ) : (line n).deg = n := rfl

/-- The sign bicharacter on `ℤ / 2` with values in `ℤ / 3`: `-1` on the pair of odd degrees
and `1` otherwise. -/
def signBicharacter : Bicharacter (ZMod 2) (ZMod 3) where
  toFun x y := (-1) ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The value of the sign bicharacter on the pair of odd degrees is `-1`. -/
theorem signBicharacter_one_one : (signBicharacter.toFun 1 1 : ZMod 3) = -1 := by decide

/-- The odd line, the object of degree `1` in the pointed category of `signBicharacter`. -/
def oddLine : Pointed signBicharacter := ⟨1⟩

theorem oddLine_deg : oddLine.deg = 1 := rfl

end TubaWenzl
