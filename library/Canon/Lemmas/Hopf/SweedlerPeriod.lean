/-
Powers of the identity in the convolution algebra of a bialgebra and their least period.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Periods of the identity under convolution

In the convolution algebra of linear maps from a bialgebra `A` to itself the powers of the identity
are the maps `h ↦ h₁ h₂ ⋯ hₙ`, and the unit is `h ↦ ε(h) 1`.

* `Hopf.convPow_id_eq_one_iff`: the `n`-th power of the identity is the unit exactly if it sends
  every `h` to `ε(h) 1`.
* `Hopf.sInf_convPow_id_eq_orderOf`: the least positive such `n`, and `0` if there is none, is the
  order of the identity.
* `Hopf.convPow_id_two_apply`: the square of the identity is multiplication after comultiplication.
-/

open Coalgebra WithConv

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The `n`-th convolution power of the identity is the unit exactly if it sends every `h` to
`ε(h) • 1`. -/
theorem convPow_id_eq_one_iff (n : ℕ) :
    toConv (LinearMap.id (R := R) (M := A)) ^ n = 1 ↔
      ∀ h : A, (toConv (LinearMap.id (R := R) (M := A)) ^ n).ofConv h =
        counit (R := R) h • (1 : A) := by
  constructor
  · intro e h
    rw [e, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  · intro e
    ext h
    rw [e h, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]

/-- The least positive `n` with `h₁ ⋯ hₙ = ε(h) 1` for all `h`, read as `0` if there is none, is
the order of the identity in the convolution algebra. -/
theorem sInf_convPow_id_eq_orderOf :
    sInf {n : ℕ | 0 < n ∧ ∀ h : A, (toConv (LinearMap.id (R := R) (M := A)) ^ n).ofConv h =
        counit (R := R) h • (1 : A)} =
      orderOf (toConv (LinearMap.id (R := R) (M := A))) := by
  set x := toConv (LinearMap.id (R := R) (M := A)) with hx
  have hset : {n : ℕ | 0 < n ∧ ∀ h : A, (x ^ n).ofConv h = counit (R := R) h • (1 : A)} =
      {n : ℕ | 0 < n ∧ x ^ n = 1} := by
    ext n
    simp only [Set.mem_ofPred_eq, hx, convPow_id_eq_one_iff]
  rw [hset]
  by_cases h : IsOfFinOrder x
  · exact (IsLeast.csInf_eq ⟨⟨h.orderOf_pos, pow_orderOf_eq_one x⟩,
      fun n hn => orderOf_le_of_pow_eq_one hn.1 hn.2⟩)
  · rw [orderOf_eq_zero h]
    convert Nat.sInf_empty
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hn e => h (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e⟩)

/-- The square of the identity under convolution is multiplication after comultiplication. -/
theorem convPow_id_two_apply (h : A) :
    (toConv (LinearMap.id (R := R) (M := A)) ^ 2).ofConv h = LinearMap.mul' R A (comul h) := by
  rw [sq, (ℛ R h).convMul_apply, ← (ℛ R h).eq, map_sum]
  simp

end Hopf
