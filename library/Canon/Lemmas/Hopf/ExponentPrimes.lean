/-
The exponent of a semisimple Hopf algebra is finite and its primes divide the dimension.
-/
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleSweedlerPower
import Canon.Lemmas.Hopf.DrinfeldElementDet
import Canon.Lemmas.Hopf.FactorizableDivisibility
import Mathlib.Data.Nat.Prime.Basic

/-!
# The primes of the exponent

Let `H` be an involutory Hopf algebra of dimension `n` over an algebraically closed field of
characteristic zero. The simple modules of `D(H)` have dimensions dividing `n ^ 2`, and on each
the determinant of the Drinfeld element is a root of unity of order dividing a power of `n`. So
a Sweedler power with index a power of `n` is trivial.

* `Hopf.exists_pow_finrank_convPow_id_eq_one`: `id ^ n ^ j = 1` for some `j`.
* `Hopf.exists_convPow_id_eq_one_and_forall_prime_dvd`: some period has only primes of `n`.
-/

open WithConv

namespace Hopf

variable (k H : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]

/-- An involutory Hopf algebra of dimension `n` has a trivial Sweedler power with index a power
of `n`. -/
theorem exists_pow_finrank_convPow_id_eq_one (hS : IsInvolutory k H) :
    ∃ j, toConv (LinearMap.id : H →ₗ[k] H) ^ (Module.finrank k H ^ j) = 1 := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  set n := Module.finrank k H with hn
  have hd : (n : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have : IsSemisimpleRing (DrinfeldDouble k H) :=
    DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS hd
  have hD : Module.finrank k (DrinfeldDouble k H) = n ^ 2 := DrinfeldDouble.finrank_eq_sq k H
  refine ⟨6, ?_⟩
  rw [show n ^ 6 = n ^ 2 * (n ^ 2) ^ 2 by ring]
  refine DrinfeldDouble.convPow_id_eq_one_of_forall_simple hS hd
    fun V _ _ _ _ hV => ⟨?_, ?_⟩
  · rw [← hD]
    exact (dvd_pow_self _ two_ne_zero).trans
      ((DrinfeldDouble.isFactorizable_rMatrix k H).sq_finrank_dvd
        (DrinfeldDouble.isInvolutory k H hS) V)
  · have : FiniteDimensional k V := by
      have : Module.Finite (DrinfeldDouble k H) V := inferInstance
      exact Module.Finite.trans (DrinfeldDouble k H) V
    rw [← hD]
    exact (DrinfeldDouble.isUniversalRMatrix_rMatrix k H).det_apply_drinfeldElement_pow
      (Algebra.lsmul k k V)

/-- An involutory Hopf algebra has a period of its Sweedler powers all whose prime factors divide
the dimension. -/
theorem exists_convPow_id_eq_one_and_forall_prime_dvd (hS : IsInvolutory k H) :
    ∃ e, 0 < e ∧ toConv (LinearMap.id : H →ₗ[k] H) ^ e = 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ e → p ∣ Module.finrank k H := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  obtain ⟨j, hj⟩ := exists_pow_finrank_convPow_id_eq_one k H hS
  exact ⟨_, pow_pos Module.finrank_pos j, hj,
    fun p hp h => hp.dvd_of_dvd_pow h⟩

end Hopf
