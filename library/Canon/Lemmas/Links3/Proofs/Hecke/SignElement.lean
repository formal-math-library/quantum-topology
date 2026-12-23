/-
The sign element of the Hecke algebra is the q-antisymmetriser.
-/
import Canon.Lemmas.KazhdanWenzl.DetLineRoot
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique

/-!
# The sign element of the Hecke algebra

The proofs on the quantum groups `O_q(SL_n)` define the sign element of the Hecke algebra with
parameter `q ^ 2` by its action on the words of length `n` in `n` letters.  It is the official
q-antisymmetriser, for every parameter.

## Main results

* `Published3.Links.SignElement.signElt_eq`
-/

open QuantumGroup.FRT

namespace Published3.Links.SignElement

variable {k : Type*} [Field k] (q : kˣ) (n : ℕ)

/-- The value of the sign functional on the sign vector is the quantum factorial. -/
theorem signFn_signVec_eq : signFn q n (signVec q n) = qFactorial (q ^ 2)⁻¹ n := by
  rw [signFn_signVec_eq_prod, Hecke.qFactorial_inv_eq_sum, Garside.Perm.sum_pow_invCount]
  simp

/-- **The sign element** is the q-antisymmetriser of the parameter `q ^ 2`. -/
theorem signElt_eq : signElt q n = Hecke.antisymmetriser (q ^ 2) n := by
  have hN := signFn_signVec_eq q n
  by_cases h : (qFactorial (q ^ 2)⁻¹ n : k) = 0
  · rw [Hecke.antisymmetriser_eq_zero _ h]
    refine wordRep_injective q n (LinearMap.ext fun x => ?_)
    rw [wordRep_signElt, hN, h, div_zero, zero_smul]
    simp
  have hN0 : signFn q n (signVec q n) ≠ 0 := hN.symm ▸ h
  refine Hecke.eq_antisymmetriser h ?_ (fun h0 => hN0 ?_) fun j => ?_
  · refine wordRep_injective q n (LinearMap.ext fun x => ?_)
    rw [map_mul, Module.End.mul_apply, wordRep_signElt, wordRep_signElt, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hN0]
  · have h1 := wordRep_signElt q n (signVec q n)
    rw [h0, div_self hN0, one_smul] at h1
    rw [← h1]
    simp
  · refine wordRep_injective q n (LinearMap.ext fun x => ?_)
    rw [map_mul, map_neg, Module.End.mul_apply, LinearMap.neg_apply, wordRep_signElt, map_smul,
      ← smul_neg]
    exact congrArg (_ • ·) ((congrArg (fun f => f (signVec q n))
      (HeckeAlgebraB.TensorRep.rep_T _ _ _ _ _ j)).trans (op_signVec q rfl))

end Published3.Links.SignElement
