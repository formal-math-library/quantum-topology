/-
The exponent of a semisimple Hopf algebra divides the cube of its dimension.
-/
import Canon.Lemmas.Hopf.DoubleDeterminant
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleSweedlerPower
import Canon.Lemmas.Hopf.FactorizableDivisibility
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# The cube bound of Etingof and Gelaki

Let `H` be an involutory Hopf algebra of dimension `n` over an algebraically closed field of
characteristic zero. On a simple module `V` of the double the Drinfeld element `u` is a scalar
`λ`, `dim V` divides `n` and `det (u | V) ^ (n ^ 2) = 1`. So `λ ^ (n ^ 3) = 1`, and the `n ^ 3`-th
Sweedler power of `H` is trivial.

* `Hopf.convPow_id_finrank_cube`: the `n ^ 3`-th power of the identity is trivial.
* `Hopf.exponent_dvd_finrank_cube_of_isSemisimpleRing`: the exponent divides `n ^ 3`.
-/

open Coalgebra WithConv

namespace Hopf

variable {k H : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]

/-- The Sweedler power with index the cube of the dimension is trivial on an involutory Hopf
algebra. -/
theorem convPow_id_finrank_cube (hS : IsInvolutory k H) :
    toConv (LinearMap.id : H →ₗ[k] H) ^ (Module.finrank k H ^ 3) = 1 := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  set n := Module.finrank k H with hn
  have hd : (n : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have : IsSemisimpleRing (DrinfeldDouble k H) :=
    DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS hd
  rw [show n ^ 3 = n * n ^ 2 by ring]
  refine DrinfeldDouble.convPow_id_eq_one_of_forall_simple hS hd
    fun V _ _ _ _ hV => ⟨?_, ?_⟩
  · refine (Nat.pow_dvd_pow_iff two_ne_zero).1 ?_
    rw [← DrinfeldDouble.finrank_eq_sq k H]
    exact (DrinfeldDouble.isFactorizable_rMatrix k H).sq_finrank_dvd
      (DrinfeldDouble.isInvolutory k H hS) V
  · have : FiniteDimensional k V := by
      have : Module.Finite (DrinfeldDouble k H) V := inferInstance
      exact Module.Finite.trans (DrinfeldDouble k H) V
    exact DrinfeldDouble.det_apply_drinfeldElement_pow_sq (Algebra.lsmul k k V)

/-- A semisimple Hopf algebra has a trivial Sweedler power of positive index, and its exponent
divides the cube of its dimension. -/
theorem exponent_dvd_finrank_cube_of_isSemisimpleRing [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower k H n h = counit (R := k) h • (1 : H)) ∧
      exponent k H ∣ Module.finrank k H ^ 3 := by
  have hS := isInvolutory_of_isSemisimpleRing k H
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  have h := convPow_id_finrank_cube hS
  refine ⟨⟨_, Nat.one_le_pow _ _ Module.finrank_pos, (convPow_id_eq_one_iff _).1 h⟩, ?_⟩
  have hexp : exponent k H = orderOf (toConv (LinearMap.id : H →ₗ[k] H)) := by
    simp only [exponent, sweedlerPower]
    exact sInf_convPow_id_eq_orderOf
  rw [hexp]
  exact orderOf_dvd_of_pow_eq_one h

end Hopf
