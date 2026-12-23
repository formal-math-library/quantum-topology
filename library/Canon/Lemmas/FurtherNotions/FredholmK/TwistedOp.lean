import Canon.Lemmas.BandInsulator.InducedFrame
import Canon.FurtherNotions.TwistedFredholm

/-!
# The action on a twisted Hilbert bundle

Elementary laws of the action of the extended group on a twisted Hilbert bundle.

## Main results

* `FurtherNotions.TwistedHilbertBundle.op_smul`: lifts act linearly or antilinearly.
* `FurtherNotions.TwistedHilbertBundle.op_kernel`: elements over the kernel act by their phases.
* `FurtherNotions.TwistedHilbertBundle.adjoint_op`: the adjoints of equivariant maps are equivariant.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace InnerProduct

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)

/-- Lifts act isometrically. -/
lemma norm_op (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) : ‖H.op e x v‖ = ‖v‖ := by
  have h := H.inner_op e x v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, τ.signConj_apply] at h
  have h' : ((‖H.op e x v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    cases hb : τ.antiFlag e <;> simpa [hb] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective h')

/-- Lifts act linearly or antilinearly. -/
lemma op_smul (e : τ.extension.carrier) (x : τ.space) (z : ℂ) (v : H.fiber) :
    H.op e x (z • v) = cjNum (τ.antiFlag e) z • H.op e x v := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, H.inner_op,
    τ.signConj_apply, cjNum]
  cases τ.antiFlag e <;> simp <;> ring

/-- The unit acts as the identity. -/
lemma op_one (x : τ.space) (v : H.fiber) : H.op 1 x v = v := by
  rw [← map_one τ.extension.ext.inl, H.op_inl, Circle.coe_one, one_smul]

/-- Elements over the kernel act by their phases. -/
lemma op_kernel {g : τ.extension.carrier} (hk : τ.extension.ext.rightHom g ∈ τ.kernel)
    (x : τ.space) (v : H.fiber) : H.op g x v = kernelPhase τ g x • v := by
  obtain ⟨n, z, rfl⟩ := exists_lift_mul_inl τ hk
  rw [H.op_mul, H.op_inl, H.op_lift, kernelPhase_eq, smul_smul,
    show τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x = x from τ.liftAct_inl z x]

/-- The action of an element undoes that of its inverse. -/
lemma op_op_inv (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) :
    H.op e x (H.op e⁻¹ (τ.liftAct e x) v) = v := by
  have hx : τ.act (τ.extension.ext.rightHom e⁻¹) (τ.liftAct e x) = x :=
    (τ.liftAct_mul _ _ _).symm.trans (by simp [EquivariantTwist.liftAct, τ.act_one])
  have h := H.op_mul e e⁻¹ (τ.liftAct e x) v
  rwa [hx, mul_inv_cancel, H.op_one, eq_comm] at h

variable {H} in
/-- The adjoints of equivariant maps are equivariant. -/
lemma adjoint_op {K : TwistedHilbertBundle τ} {W : τ.space → K.fiber →L[ℂ] H.fiber}
    {e : τ.extension.carrier} {x : τ.space}
    (h : ∀ z, W (τ.act (τ.extension.ext.rightHom e) x) (K.op e x z) = H.op e x (W x z))
    (w : H.fiber) :
    ((W (τ.act (τ.extension.ext.rightHom e) x))†) (H.op e x w) = K.op e x (((W x)†) w) := by
  refine ext_inner_right ℂ fun z => ?_
  rw [← K.op_op_inv e x z, ContinuousLinearMap.adjoint_inner_left, h, H.inner_op, K.inner_op,
    ContinuousLinearMap.adjoint_inner_left]

end TwistedHilbertBundle

end FurtherNotions

end
