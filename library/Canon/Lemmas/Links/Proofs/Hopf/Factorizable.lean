import Canon.Bridge.Proofs.Hennings.KerlerMirror

/-!
# Factorizable Hopf algebras

A universal R-matrix `R` is factorizable when the contraction of `R₂₁ R` with linear forms is a
bijection from the dual to the algebra. In `Hopf.IsFactorizable` the form is applied to the second
leg of `R₂₁ R`, in `Canon.IsFactorizable` to the first. Over every commutative ring, and for every
Hopf algebra, the two conditions are equivalent: each of them gives the algebra a finite dual basis.

## Main results

* `Published.Links.Factorizable.bijective_lid_rTensor_iff`: one contraction of a two-tensor is
  bijective exactly when the other is.
* `Published.Links.Factorizable.isFactorizable_iff`: the two notions agree.
-/

open scoped TensorProduct

namespace Published.Links.Factorizable

section Contraction

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

/-- The two contractions of a two-tensor are transposes of each other. -/
theorem apply_lid_rTensor (Q : M ⊗[k] M) (f g : Module.Dual k M) :
    f (TensorProduct.lid k M (g.rTensor M Q)) = g (TensorProduct.rid k M (f.lTensor M Q)) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- If the contraction with the second leg of a two-tensor is bijective, so is that with the first
leg. -/
theorem bijective_lid_rTensor {Q : M ⊗[k] M}
    (h : Function.Bijective fun f : Module.Dual k M =>
      TensorProduct.rid k M (f.lTensor M Q)) :
    Function.Bijective fun f : Module.Dual k M => TensorProduct.lid k M (f.rTensor M Q) := by
  let r : Module.Dual k M →ₗ[k] M := (TensorProduct.rid k M).toLinearMap ∘ₗ
    LinearMap.applyₗ Q ∘ₗ LinearMap.lTensorHom M
  let e : Module.Dual k M ≃ₗ[k] M := LinearEquiv.ofBijective r h
  have he : ∀ f, e f = TensorProduct.rid k M (f.lTensor M Q) := fun _ => rfl
  have hsep : ∀ a : M, (∀ f : Module.Dual k M, f a = 0) → a = 0 := by
    intro a ha
    have key : ∀ P : M ⊗[k] M, TensorProduct.rid k M ((e.symm a).lTensor M P) = 0 := by
      intro P
      induction P using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have := ha (e.symm.toLinearMap.flip y)
        rw [LinearMap.flip_apply, LinearEquiv.coe_coe] at this
        simp [this]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    rw [← e.apply_symm_apply a, he, key]
  refine ⟨fun g g' hg => LinearMap.ext fun x => ?_, fun a => ?_⟩
  · obtain ⟨f, rfl⟩ := h.2 x
    rw [← apply_lid_rTensor, ← apply_lid_rTensor]
    exact congrArg f hg
  · refine ⟨Module.Dual.eval k M a ∘ₗ e.symm.toLinearMap, ?_⟩
    refine sub_eq_zero.1 (hsep _ fun f => ?_)
    rw [map_sub, apply_lid_rTensor, ← he]
    simp

/-- One contraction of a two-tensor with linear forms is bijective exactly when the other is. -/
theorem bijective_lid_rTensor_iff (Q : M ⊗[k] M) :
    (Function.Bijective fun f : Module.Dual k M => TensorProduct.lid k M (f.rTensor M Q)) ↔
      Function.Bijective fun f : Module.Dual k M => TensorProduct.rid k M (f.lTensor M Q) := by
  refine ⟨fun h => ?_, bijective_lid_rTensor⟩
  have hc : ∀ (P : M ⊗[k] M) (f : Module.Dual k M),
      TensorProduct.rid k M (f.lTensor M (TensorProduct.comm k M M P)) =
        TensorProduct.lid k M (f.rTensor M P) := by
    intro P f
    induction P using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h' := bijective_lid_rTensor (Q := TensorProduct.comm k M M Q) (by simpa only [hc] using h)
  simpa only [← hc, TensorProduct.comm_comm] using h'

end Contraction

/-- **The two notions of factorizable Hopf algebra agree.** For every Hopf algebra `A` over a
commutative ring, a two-tensor `R` is factorizable in the sense of `Canon.IsFactorizable`, where the
linear forms are applied to the first leg of `R₂₁ R`, exactly when it is factorizable in the sense
of `Hopf.IsFactorizable`, where they are applied to the second leg. -/
theorem isFactorizable_iff {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (R : A ⊗[k] A) :
    Canon.IsFactorizable R ↔ Hopf.IsFactorizable k R :=
  ⟨fun h => { toIsUniversalRMatrix := .ofOther h.isUniversalRMatrix
              bijective := (bijective_lid_rTensor_iff _).1 h.bijective },
    fun h => { isUniversalRMatrix := h.toIsUniversalRMatrix.toOther
               bijective := (bijective_lid_rTensor_iff _).2 h.bijective }⟩

end Published.Links.Factorizable
