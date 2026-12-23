/-
Connected twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End

/-!
# Connected twisted spaces

## Main results

* `FurtherProofs.PropertyP.hasNoInvariants_pairTwist`: no imaginary quaternion is invariant.
* `FurtherProofs.PropertyP.TwistedSpace.IsConnected.preconnectedSpace`: the quotient by the group.
-/

open scoped Quaternion
open Set

namespace FurtherProofs.PropertyP

/-- No imaginary quaternion commutes with the quaternions `i` and `j`. -/
theorem hasNoInvariants_pairTwist : HasNoInvariants pairTwist := fun v hv h => by
  have h1 : unitI * v = v * unitI := by simpa [pairTwist] using h ![-1, 1]
  have h2 : unitJ * v = v * unitJ := by simpa [pairTwist] using h ![1, -1]
  have h3 := congrArg (fun w : ℍ[ℝ] => (w.imJ, w.imK)) h1
  have h4 := congrArg (fun w : ℍ[ℝ] => w.imK) h2
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Prod.mk.injEq] at h3 h4
  simp only [unitI, unitJ, zero_mul, mul_zero, one_mul, mul_one] at h3 h4
  ext
  · exact hv
  · rw [Quaternion.imI_zero]
    linarith
  · rw [Quaternion.imJ_zero]
    linarith
  · rw [Quaternion.imK_zero]
    linarith

/-- The quotient of a connected twisted space by its group is connected. -/
theorem TwistedSpace.IsConnected.preconnectedSpace {X : TwistedSpace} (h : X.IsConnected) :
    PreconnectedSpace (MulAction.orbitRel.Quotient (Fin 2 → ℤˣ) X) :=
  preconnectedSpace_iff_clopen.2 fun s hs => by
    rcases s.eq_empty_or_nonempty with h1 | h1
    · exact .inl h1
    refine .inr (eq_univ_of_forall fun y => ?_)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact (h.2 ((Quotient.mk _) ⁻¹' s) (hs.preimage continuous_quotient_mk') (fun g x hx => by
      rwa [mem_preimage, show (Quotient.mk _ (g • x) : MulAction.orbitRel.Quotient _ X) =
        Quotient.mk _ x from Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)])
      (h1.preimage Quotient.mk_surjective)).superset (mem_univ x)

end FurtherProofs.PropertyP
