import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic

/-!
# The monoid of unbounded monotone self-maps of the natural numbers

The unbounded monotone maps from the natural numbers to themselves form a monoid under
composition, preordered pointwise: a 2-category with one object in which adjoints are Galois
connections. Every such map `x` has a left adjoint among them, sending `a` to the least `b` with
`a ≤ x b`. A right adjoint of `x` would have to send `0` to a number `b` with `x b ≤ 0`, so the
successor map has none. Adjoints on the two sides are therefore independent conditions. In a
finite example they are not: there taking left adjoints is a bijection of the classes of
1-morphisms.

## Main definitions

* `HigherCat.UnboundedEnd`: the preordered monoid of unbounded monotone self-maps of `ℕ`, with
  the product in diagrammatic order.
* `HigherCat.UnboundedEnd.leftAdjoint`, `HigherCat.UnboundedEnd.succ`.

## Main results

* `HigherCat.UnboundedEnd.galoisConnection_iff`: the adjoint pairs are the Galois connections.
* `HigherCat.UnboundedEnd.exists_left_adjoint`: every element has a left adjoint.
* `HigherCat.UnboundedEnd.not_exists_right_adjoint_succ`: the successor has no right adjoint.
-/

namespace HigherCat

/-- An unbounded monotone map from the natural numbers to themselves. These maps are multiplied
in diagrammatic order: `f * g` is `f` followed by `g`. -/
structure UnboundedEnd where
  /-- The underlying monotone map. -/
  toOrderHom : ℕ →o ℕ
  /-- The map takes arbitrarily large values. -/
  unbounded : ∀ b, ∃ a, b ≤ toOrderHom a

namespace UnboundedEnd

instance instMonoid : Monoid UnboundedEnd where
  mul f g := ⟨g.toOrderHom.comp f.toOrderHom, fun b => by
    obtain ⟨a', ha'⟩ := g.unbounded b
    obtain ⟨a, ha⟩ := f.unbounded a'
    exact ⟨a, ha'.trans (g.toOrderHom.monotone ha)⟩⟩
  one := ⟨OrderHom.id, fun b => ⟨b, le_rfl⟩⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

instance instPreorder : Preorder UnboundedEnd :=
  Preorder.lift UnboundedEnd.toOrderHom

instance instMulLeftMono : MulLeftMono UnboundedEnd :=
  ⟨fun f _ _ h a => h (f.toOrderHom a)⟩

instance instMulRightMono : MulRightMono UnboundedEnd :=
  ⟨fun f _ _ h a => f.toOrderHom.monotone (h a)⟩

theorem mul_apply (f g : UnboundedEnd) (a : ℕ) :
    (f * g).toOrderHom a = g.toOrderHom (f.toOrderHom a) := rfl

theorem one_apply (a : ℕ) : (1 : UnboundedEnd).toOrderHom a = a := rfl

theorem le_iff (f g : UnboundedEnd) : f ≤ g ↔ ∀ a, f.toOrderHom a ≤ g.toOrderHom a := Iff.rfl

/-- The left adjoint of an unbounded monotone map `x`: it sends `a` to the least `b` with
`a ≤ x b`. -/
def leftAdjoint (x : UnboundedEnd) : UnboundedEnd where
  toOrderHom :=
    { toFun := fun a => Nat.find (x.unbounded a)
      monotone' := fun a a' h =>
        Nat.find_min' (x.unbounded a) (h.trans (Nat.find_spec (x.unbounded a'))) }
  unbounded := fun b => ⟨x.toOrderHom b + 1, by
    by_contra hb
    have h1 : x.toOrderHom b + 1 ≤ x.toOrderHom (Nat.find (x.unbounded (x.toOrderHom b + 1))) :=
      Nat.find_spec (x.unbounded (x.toOrderHom b + 1))
    have h2 := x.toOrderHom.monotone (le_of_not_ge hb)
    exact absurd (h1.trans h2) (Nat.not_succ_le_self _)⟩

/-- The unit of the adjunction: every `a` lies below the value of `x` at the left adjoint. -/
theorem one_le_leftAdjoint_mul (x : UnboundedEnd) : 1 ≤ x.leftAdjoint * x := fun a =>
  Nat.find_spec (x.unbounded a)

/-- The counit of the adjunction: the left adjoint of `x`, applied to `x a`, is at most `a`. -/
theorem mul_leftAdjoint_le_one (x : UnboundedEnd) : x * x.leftAdjoint ≤ 1 := fun a =>
  Nat.find_min' (x.unbounded (x.toOrderHom a)) le_rfl

/-- Every unbounded monotone self-map of the natural numbers has a left adjoint. -/
theorem exists_left_adjoint (x : UnboundedEnd) : ∃ y : UnboundedEnd, 1 ≤ y * x ∧ x * y ≤ 1 :=
  ⟨x.leftAdjoint, x.one_le_leftAdjoint_mul, x.mul_leftAdjoint_le_one⟩

/-- Two unbounded monotone maps `l` and `u` form a Galois connection exactly when the identity
lies below `l` followed by `u` and `u` followed by `l` lies below the identity. -/
theorem galoisConnection_iff (l u : UnboundedEnd) :
    GaloisConnection l.toOrderHom u.toOrderHom ↔ 1 ≤ l * u ∧ u * l ≤ 1 :=
  ⟨fun h => ⟨fun a => h.le_u_l a, fun a => h.l_u_le a⟩,
    fun h => GaloisConnection.monotone_intro u.toOrderHom.monotone l.toOrderHom.monotone h.1 h.2⟩

/-- The successor map. -/
def succ : UnboundedEnd where
  toOrderHom := ⟨Nat.succ, fun _ _ h => Nat.succ_le_succ h⟩
  unbounded := fun b => ⟨b, Nat.le_succ b⟩

/-- The successor map has no right adjoint: a right adjoint `y` would satisfy `y 0 + 1 ≤ 0`. -/
theorem not_exists_right_adjoint_succ : ¬ ∃ y : UnboundedEnd, 1 ≤ succ * y ∧ y * succ ≤ 1 := by
  rintro ⟨y, -, h⟩
  exact Nat.not_succ_le_zero _ (h 0)

end UnboundedEnd

end HigherCat
