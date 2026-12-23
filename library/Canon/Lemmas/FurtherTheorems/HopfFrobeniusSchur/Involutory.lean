/-
The antipode and the dimension of a semisimple and cosemisimple Hopf algebra.
-/
import Canon.Lemmas.StandardForms.FrobeniusSchur.EtingofGelaki
import Canon.Lemmas.StandardForms.FrobeniusSchur.Indicator

/-!
# The antipode and the dimension of a semisimple and cosemisimple Hopf algebra

* `FurtherTheorems.HopfFrobeniusSchur.isInvolutory_and_finrank_ne_zero`: the antipode is an involution
  and the dimension is not zero in the field.
-/

open Coalgebra

namespace FurtherTheorems.HopfFrobeniusSchur

/-- Let `H` be a semisimple Hopf algebra of finite dimension whose dual algebra is semisimple too if
the field has positive characteristic. Then the antipode is an involution and the dimension is not
zero in the field. -/
theorem isInvolutory_and_finrank_ne_zero {k H : Type*} [Field k] [IsAlgClosed k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → IsSemisimpleRing (Hopf.Dual k H)) :
    Hopf.IsInvolutory k H ∧ (Module.finrank k H : k) ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    have hdual := hk p hpp.ne_zero hp
    obtain ⟨φ, hφ, hφ1⟩ :=
      StandardForms.FrobeniusSchur.exists_integralOn_of_isSemisimpleRing_dual (k := k) (H := H)
    have hS := StandardForms.FrobeniusSchur.isInvolutory_of_cosemisimple hφ hφ1 p
    exact ⟨hS, StandardForms.FrobeniusSchur.finrank_ne_zero hS hdual⟩
  · have := CharP.charP_to_charZero k
    have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
    exact ⟨Hopf.isInvolutory_of_isSemisimpleRing k H, Nat.cast_ne_zero.2 Module.finrank_pos.ne'⟩

end FurtherTheorems.HopfFrobeniusSchur
