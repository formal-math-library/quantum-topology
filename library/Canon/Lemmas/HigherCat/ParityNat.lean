/-
The natural numbers up to parity, a preordered commutative monoid that is not a partial order.
-/
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# The natural numbers up to parity

The natural numbers under addition, preordered by `a ≤ b` when `a` and `b` have the same
parity, form a preordered commutative monoid in which `a ≤ b` and `b ≤ a` do not force
`a = b`. As a symmetric monoidal category, its objects are the natural numbers, two of them
are isomorphic exactly when they have the same parity, and the monoidal product is the sum:
it is equivalent to the group `ℤ/2`, without being skeletal.
-/

namespace HigherCat

/-- A natural number, with the order and the monoid structure of the natural numbers up to
parity. -/
structure ParityNat : Type where
  /-- The natural number. -/
  val : ℕ

namespace ParityNat

/-- The monoid of the natural numbers under addition, written multiplicatively. -/
instance instCommMonoid : CommMonoid ParityNat where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := congrArg ParityNat.mk (Nat.add_assoc a.val b.val c.val)
  one_mul a := congrArg ParityNat.mk (Nat.zero_add a.val)
  mul_one a := congrArg ParityNat.mk (Nat.add_zero a.val)
  mul_comm a b := congrArg ParityNat.mk (Nat.add_comm a.val b.val)

/-- The preorder in which `a ≤ b` when `a` and `b` have the same parity. -/
instance instPreorder : Preorder ParityNat where
  le a b := a.val % 2 = b.val % 2
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'

/-- Sums of numbers of the same parity have the same parity. -/
instance instMulLeftMono : MulLeftMono ParityNat :=
  ⟨fun a b c (h : b.val % 2 = c.val % 2) =>
    (show (a.val + b.val) % 2 = (a.val + c.val) % 2 by omega)⟩

/-- The product is the sum of the numbers. -/
theorem val_mul (a b : ParityNat) : (a * b).val = a.val + b.val := rfl

/-- The unit is the number `0`. -/
theorem val_one : (1 : ParityNat).val = 0 := rfl

/-- The order compares parities. -/
theorem le_iff (a b : ParityNat) : a ≤ b ↔ a.val % 2 = b.val % 2 := Iff.rfl

end ParityNat

end HigherCat
