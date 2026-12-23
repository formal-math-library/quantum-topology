import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Lift

/-!
# The bicyclic monoid as an ordered monoid

A pair `(i, j)` of natural numbers stands for the monotone map `n ↦ (n - i) + j` of the natural
numbers, with truncated subtraction.  These maps are closed under composition, in diagrammatic
order, and form the bicyclic monoid; the pointwise order makes the product monotone.  The
idempotents above `1` are the pairs `(i, i)`, and each of them is a product `(i, 0) * (0, i)`
while `(0, i) * (i, 0)` is `1`.  Only `1` is invertible.

## Main definitions and results

* `HigherCat.Bicyclic`, a monoid and a partial order with monotone product.
* `HigherCat.Bicyclic.eq_one_of_isUnit`, `HigherCat.Bicyclic.eq_mk_of_one_le_of_mul_self`.
-/

universe u

namespace HigherCat

/-- A pair of natural numbers, read as the map `n ↦ (n - left) + right`. -/
@[ext]
structure Bicyclic : Type u where
  /-- The number taken away. -/
  left : ℕ
  /-- The number added. -/
  right : ℕ

namespace Bicyclic

/-- The value of the map at a natural number. -/
def apply (x : Bicyclic.{u}) (n : ℕ) : ℕ := n - x.left + x.right

instance : Mul Bicyclic.{u} :=
  ⟨fun x y => ⟨x.left + (y.left - x.right), y.right + (x.right - y.left)⟩⟩

instance : One Bicyclic.{u} := ⟨⟨0, 0⟩⟩

/-- The left entry of a product. -/
@[simp]
theorem mul_left (x y : Bicyclic.{u}) : (x * y).left = x.left + (y.left - x.right) := rfl

/-- The right entry of a product. -/
@[simp]
theorem mul_right (x y : Bicyclic.{u}) : (x * y).right = y.right + (x.right - y.left) := rfl

/-- The left entry of `1`. -/
@[simp]
theorem one_left : (1 : Bicyclic.{u}).left = 0 := rfl

/-- The right entry of `1`. -/
@[simp]
theorem one_right : (1 : Bicyclic.{u}).right = 0 := rfl

instance : Monoid Bicyclic.{u} where
  mul_assoc x y z := by ext <;> simp <;> omega
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

/-- The product is the composite of the maps, in diagrammatic order. -/
theorem apply_mul (x y : Bicyclic.{u}) (n : ℕ) : (x * y).apply n = y.apply (x.apply n) := by
  simp only [apply, mul_left, mul_right]
  omega

instance : LE Bicyclic.{u} := ⟨fun x y => ∀ n, x.apply n ≤ y.apply n⟩

/-- The order in terms of the entries. -/
theorem le_iff {x y : Bicyclic.{u}} :
    x ≤ y ↔ x.right ≤ y.right ∧ x.right + y.left ≤ y.right + x.left := by
  refine ⟨fun h => ?_, fun h n => ?_⟩
  · have h0 := h 0
    have h1 := h (x.left + y.left)
    simp only [apply] at h0 h1
    omega
  · simp only [apply]
    omega

instance : PartialOrder Bicyclic.{u} where
  le_refl x n := le_rfl
  le_trans x y z h h' n := (h n).trans (h' n)
  le_antisymm x y h h' := by
    rw [le_iff] at h h'
    ext <;> omega

instance : MulLeftMono Bicyclic.{u} :=
  ⟨fun x y z h n => by
    rw [apply_mul, apply_mul]
    exact h _⟩

instance : MulRightMono Bicyclic.{u} :=
  ⟨fun x y z h n => by
    show (y * x).apply n ≤ (z * x).apply n
    rw [apply_mul, apply_mul]
    have := h n
    simp only [apply] at this ⊢
    omega⟩

/-- Only `1` is invertible. -/
theorem eq_one_of_isUnit {x : Bicyclic.{u}} (h : IsUnit x) : x = 1 := by
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.1 h
  rw [Bicyclic.ext_iff] at hxy hyx ⊢
  simp only [mul_left, mul_right, one_left, one_right] at hxy hyx ⊢
  omega

/-- The idempotents above `1` are the pairs with equal entries. -/
theorem eq_mk_of_one_le_of_mul_self {a : Bicyclic.{u}} (h₁ : 1 ≤ a) (ha : a * a = a) :
    a = ⟨a.left, a.left⟩ := by
  have h := (le_iff.1 h₁).2
  have h' : a.right + (a.right - a.left) = a.right := congrArg Bicyclic.right ha
  simp only [one_left, one_right] at h
  exact Bicyclic.ext rfl (show a.right = a.left by omega)

/-- A pair with equal entries is an idempotent above `1`. -/
theorem one_le_mk (i : ℕ) : (1 : Bicyclic.{u}) ≤ ⟨i, i⟩ :=
  le_iff.2 (by simp)

/-- A pair with equal entries is an idempotent. -/
theorem mk_mul_self (i : ℕ) : (⟨i, i⟩ : Bicyclic.{u}) * ⟨i, i⟩ = ⟨i, i⟩ := by
  ext <;> simp

/-- A pair with equal entries is the product of the bimodules to and from `1`. -/
theorem mk_zero_mul_zero_mk (i : ℕ) : (⟨i, 0⟩ : Bicyclic.{u}) * ⟨0, i⟩ = ⟨i, i⟩ := by
  ext <;> simp

/-- The bimodules from and to `1` compose to `1`. -/
theorem zero_mk_mul_mk_zero (i : ℕ) : (⟨0, i⟩ : Bicyclic.{u}) * ⟨i, 0⟩ = 1 := by
  ext <;> simp

/-- The bimodule to `1` is a module over the idempotent. -/
theorem mk_mul_mk_zero (i : ℕ) : (⟨i, i⟩ : Bicyclic.{u}) * ⟨i, 0⟩ = ⟨i, 0⟩ := by
  ext <;> simp

/-- The bimodule from `1` is a module over the idempotent. -/
theorem zero_mk_mul_mk (i : ℕ) : (⟨0, i⟩ : Bicyclic.{u}) * ⟨i, i⟩ = ⟨0, i⟩ := by
  ext <;> simp

end Bicyclic

end HigherCat
