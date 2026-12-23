import Canon.Lemmas.Lie.FixedPointFreePair.Fixed
import Canon.Lemmas.Links.Lie.Abelian
import Canon.Lemmas.Links.Lie.FiniteOrder
import Canon.Published.Lie.FixedPointFreePair

/-!
# Fixed-point-free pairs of automorphisms, with and without a period

The predicate `Published.Lie.IsFixedPointFreePair` says that two commuting automorphisms without a
common nonzero fixed vector have finite order. The structure `LieAlgebra.FixedPointFreePair`
consists of two commuting automorphisms of a complex Lie algebra without a common nonzero fixed
vector and a positive exponent for which the power of the first one is the identity.

## Main results

* `Published.Links.FixedPointFreePair.isFixedPointFreePair_iff`: two automorphisms satisfy the
  predicate exactly when they belong to such a structure and the second has finite order.
* `Published.Links.FixedPointFreePair.equiv`: the structures whose second automorphism has finite
  order are the pairs that satisfy the predicate, with any positive exponent of the first
  automorphism.
* `Published.Links.FixedPointFreePair.isFixedPointFreePair_iff_of_isKilling`: on a semisimple Lie
  algebra, and in particular on a simple one, the two notions agree without this condition.
* `Published.Links.FixedPointFreePair.exists_not_isFixedPointFreePair`: on an abelian Lie algebra
  the second automorphism of such a structure can have infinite order.
-/

namespace Published.Links.FixedPointFreePair

open LieAlgebra (FixedPointFreePair)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- A power of an automorphism is the identity as a linear bijection exactly when it is as a linear
map. -/
theorem pow_eq_one_iff (A : g ≃ₗ⁅ℂ⁆ g) (n : ℕ) :
    A.toLinearEquiv ^ n = 1 ↔ (A : Module.End ℂ g) ^ n = 1 := by
  rw [← LinearEquiv.toLinearMap_injective.eq_iff]
  exact Eq.congr_left (map_pow LinearEquiv.automorphismGroup.toLinearMapMonoidHom _ n)

/-- **`LieAlgebra.FixedPointFreePair` agrees with `Published.Lie.IsFixedPointFreePair`.** For a
complex Lie algebra the structures of the first kind whose second automorphism has finite order are
the pairs of automorphisms with the second property, together with a positive exponent for which the
power of the first automorphism is the identity. -/
def equiv : {P : FixedPointFreePair g // IsOfFinOrder P.B.toLinearEquiv} ≃
    {P : ((g ≃ₗ⁅ℂ⁆ g) × (g ≃ₗ⁅ℂ⁆ g)) × ℕ // Lie.IsFixedPointFreePair P.1.1 P.1.2 ∧ 0 < P.2 ∧
      P.1.1.toLinearEquiv ^ P.2 = 1} where
  toFun P := ⟨((P.1.A, P.1.B), P.1.order), ⟨P.1.commute, isOfFinOrder_iff_pow_eq_one.2
    ⟨P.1.order, P.1.order_pos, (pow_eq_one_iff _ _).2 P.1.pow_order⟩, P.2, P.1.eq_zero⟩,
      P.1.order_pos, (pow_eq_one_iff _ _).2 P.1.pow_order⟩
  invFun P := ⟨⟨P.1.1.1, P.1.1.2, P.1.2, P.2.2.1, (pow_eq_one_iff _ _).1 P.2.2.2, P.2.1.comm,
    P.2.1.eq_zero⟩, P.2.1.isOfFinOrder_right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two automorphisms of a complex Lie algebra satisfy `Published.Lie.IsFixedPointFreePair`
exactly when they belong to a structure `LieAlgebra.FixedPointFreePair` and the second of them has
finite order. -/
theorem isFixedPointFreePair_iff (A B : g ≃ₗ⁅ℂ⁆ g) :
    Lie.IsFixedPointFreePair A B ↔
      IsOfFinOrder B.toLinearEquiv ∧ ∃ P : FixedPointFreePair g, P.A = A ∧ P.B = B := by
  constructor
  · intro h
    obtain ⟨n, hn, hA⟩ := isOfFinOrder_iff_pow_eq_one.1 h.isOfFinOrder_left
    exact ⟨h.isOfFinOrder_right, equiv.symm ⟨((A, B), n), h, hn, hA⟩, rfl, rfl⟩
  · rintro ⟨hB, P, rfl, rfl⟩
    exact (equiv ⟨P, hB⟩).2.1

/-- On a semisimple complex Lie algebra of finite dimension, and in particular on a simple one, two
automorphisms satisfy `Published.Lie.IsFixedPointFreePair` exactly when they belong to a structure
`LieAlgebra.FixedPointFreePair`. -/
theorem isFixedPointFreePair_iff_of_isKilling [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]
    (A B : g ≃ₗ⁅ℂ⁆ g) :
    Lie.IsFixedPointFreePair A B ↔ ∃ P : FixedPointFreePair g, P.A = A ∧ P.B = B := by
  rw [isFixedPointFreePair_iff, and_iff_right_of_imp]
  rintro ⟨P, rfl, rfl⟩
  exact (CommutingPair.isOfFinOrder_of_forall_eq_zero P.commute P.eq_zero).2

section Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The change of sign and multiplication by `2` on the abelian Lie algebra `ℂ` belong to a
structure `LieAlgebra.FixedPointFreePair` but do not satisfy `Published.Lie.IsFixedPointFreePair`,
since the second of them has infinite order. -/
theorem exists_not_isFixedPointFreePair :
    ∃ P : FixedPointFreePair ℂ, ¬Lie.IsFixedPointFreePair P.A P.B := by
  refine ⟨⟨Lie.ofLinearEquiv (LinearEquiv.neg ℂ),
    Lie.ofLinearEquiv (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero), 2, two_pos, ?_, fun x => ?_,
    fun x hx _ => ?_⟩, fun h => ?_⟩
  · ext
    simp [pow_two]
  · simp
  · exact neg_eq_self.1 (by simpa using hx)
  · obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h.isOfFinOrder_right
    have key : ∀ k : ℕ, ((Lie.ofLinearEquiv (LinearEquiv.smulOfNeZero ℂ ℂ 2
        two_ne_zero)).toLinearEquiv ^ k) 1 = (2 : ℂ) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih]; simp [pow_succ']
    have h2 : (2 : ℂ) ^ n = 1 := (key n).symm.trans (by rw [h1]; rfl)
    have h3 : (2 : ℝ) ^ n = 1 := by exact_mod_cast h2
    exact absurd h3 (one_lt_pow₀ one_lt_two hn.ne').ne'

end Abelian

end Published.Links.FixedPointFreePair
