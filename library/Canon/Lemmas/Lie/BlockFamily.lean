import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Block families of endomorphisms of a Lie algebra

A Lie algebra that is the product of finitely many ideals `g_a` has the projections
`π a : g → g` onto the factors: endomorphisms of the Lie algebra that add up to the identity,
with `π a ∘ π b = 0` and `⁅π a x, π b y⁆ = 0` for `a ≠ b`.  Such a family is called a block
family here; it is the form in which a decomposition of a semisimple Lie algebra into blocks of
simple ideals is used, without subalgebras as types.

## Main definitions

* `LieAlgebra.IsBlockFamily`: the conditions on a family of endomorphisms.
-/

namespace LieAlgebra

variable {k g A : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] [Fintype A] [DecidableEq A]

/-- A family `π a` of endomorphisms of a Lie algebra, indexed by a finite type, is a block
family when `∑ a, π a x = x` for all `x`, the images of `π a` and `π b` commute for `a ≠ b`, and
`π a ∘ π b` is `π a` for `a = b` and `0` otherwise: the `π a` are the projections of a
decomposition of the Lie algebra as a product of ideals. -/
structure IsBlockFamily (π : A → g →ₗ⁅k⁆ g) : Prop where
  /-- The endomorphisms add up to the identity. -/
  sum_apply : ∀ x, ∑ a, π a x = x
  /-- The images of two different members commute. -/
  lie_eq_zero : ∀ a b, a ≠ b → ∀ x y, ⁅π a x, π b y⁆ = 0
  /-- The members are orthogonal idempotents. -/
  comp_apply : ∀ a b x, π a (π b x) = if a = b then π a x else 0

namespace IsBlockFamily

variable {π : A → g →ₗ⁅k⁆ g}

/-- Each member of a block family is idempotent. -/
theorem apply_apply (hπ : IsBlockFamily π) (a : A) (x : g) : π a (π a x) = π a x := by
  rw [hπ.comp_apply, if_pos rfl]

/-- Two different members of a block family compose to zero. -/
theorem apply_apply_of_ne (hπ : IsBlockFamily π) {a b : A} (hab : a ≠ b) (x : g) :
    π a (π b x) = 0 := by
  rw [hπ.comp_apply, if_neg hab]

end IsBlockFamily

end LieAlgebra
