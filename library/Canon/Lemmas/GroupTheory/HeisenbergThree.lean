/-
The Heisenberg group over the integers modulo 3: the group of order 27 of the triples `(a, b, c)`
with the product `(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`, that is, of the upper
unitriangular 3 × 3 matrices.  The commutator of `x = (1, 0, 0)` and `y = (0, 1, 0)` is the
central element `z = (0, 0, 1)` of order 3, which is not conjugate to its inverse.  Used in the
examples for the moduli of flat bundles with prescribed holonomy.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-- The Heisenberg group over the integers modulo 3: the triple `(a, b, c)` stands for the upper
unitriangular matrix with the entries `a`, `b` next to the diagonal and `c` in the corner. -/
@[ext]
structure HeisenbergThree where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

namespace HeisenbergThree

/-- The group structure of the Heisenberg group over the integers modulo 3: the product of `(a, b,
c)` and `(a', b', c')` is `(a + a', b + b', c + c' + a * b')`. -/
instance : Group HeisenbergThree where
  mul p q := ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩
  one := ⟨0, 0, 0⟩
  inv p := ⟨-p.a, -p.b, -p.c + p.a * p.b⟩
  mul_assoc p q r := HeisenbergThree.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    show p.c + q.c + p.a * q.b + r.c + (p.a + q.a) * r.b =
      p.c + (q.c + r.c + q.a * r.b) + p.a * (q.b + r.b)
    ring)
  one_mul p := HeisenbergThree.ext (zero_add _) (zero_add _) (by
    show 0 + p.c + 0 * p.b = p.c
    ring)
  mul_one p := HeisenbergThree.ext (add_zero _) (add_zero _) (by
    show p.c + 0 + p.a * 0 = p.c
    ring)
  inv_mul_cancel p := HeisenbergThree.ext (neg_add_cancel _) (neg_add_cancel _) (by
    show -p.c + p.a * p.b + p.c + -p.a * p.b = 0
    ring)

/-- The element `(1, 0, 0)`. -/
def x : HeisenbergThree := ⟨1, 0, 0⟩

/-- The element `(0, 1, 0)`. -/
def y : HeisenbergThree := ⟨0, 1, 0⟩

/-- The central element `(0, 0, 1)`. -/
def z : HeisenbergThree := ⟨0, 0, 1⟩

/-- The commutator of `x` and `y` is `z`. -/
theorem commutator_x_y : x * y * x⁻¹ * y⁻¹ = z := by decide

/-- The commutator of `y` and `x` is the inverse of `z`. -/
theorem commutator_y_x : y * x * y⁻¹ * x⁻¹ = z⁻¹ := by decide

/-- The element `z` is central. -/
theorem conj_z (k : HeisenbergThree) : k * z * k⁻¹ = z := by
  revert k
  decide

/-- The element `z` is not conjugate to its inverse. -/
theorem not_isConj_z_inv : ¬ IsConj z⁻¹ z := by
  intro h
  obtain ⟨k, hk⟩ := isConj_iff.1 h
  have h1 : ∀ k : HeisenbergThree, k * z⁻¹ * k⁻¹ ≠ z := by decide
  exact h1 k hk

end HeisenbergThree
