/-
The character of the regular comodule of a finite free Hopf algebra, as an element of the Hopf
algebra, and its square.
-/
import Canon.Lemmas.Hopf.Maschke

/-!
# The regular element of a Hopf algebra

Let `H` be a Hopf algebra over a commutative ring `k`, finite free as a module. The regular
element is the `x ∈ H` with `φ x = tr (a ↦ ∑ φ(a₁) a₂)` for every linear form `φ`, that is, the
character of the regular representation of the dual algebra. A comodule tensor `H` is a multiple
of `H`, which gives `x * x = dim H • x`; and `S (S x) = x`, the antipode being bijective.

* `Hopf.galoisMap g`: the map `a ⊗ b ↦ ∑ a * g b₁ ⊗ b₂`; it composes by convolution.
* `Hopf.legsMap Φ`: the map `a ⊗ b ↦ ∑ Φ(a₁ ⊗ b₁) a₂ ⊗ b₂`.
* `Hopf.regularElement k H`, `Hopf.regularElement_mul_self`,
  `Hopf.antipode_antipode_regularElement`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- For a linear map `g : H → H`, the endomorphism `a ⊗ b ↦ ∑ a * g b₁ ⊗ b₂` of `H ⊗ H`. -/
noncomputable def galoisMap (g : H →ₗ[k] H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H).rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    ((g.rTensor H) ∘ₗ comul).lTensor H

/-- The value of `galoisMap` on `a ⊗ b` for a chosen expression of `Δ b`. -/
theorem galoisMap_tmul (g : H →ₗ[k] H) (a : H) {b : H} {ι : Type*} (s : Finset ι) (l r : ι → H)
    (hb : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul b) :
    galoisMap g (a ⊗ₜ[k] b) = ∑ i ∈ s, (a * g (l i)) ⊗ₜ[k] r i := by
  simp [galoisMap, ← hb, TensorProduct.tmul_sum]

/-- `galoisMap g ∘ galoisMap g' = galoisMap (g' * g)` for the convolution product. -/
theorem galoisMap_comp (g g' : H →ₗ[k] H) :
    galoisMap g ∘ₗ galoisMap g' = galoisMap (toConv g' * toConv g).ofConv := by
  refine TensorProduct.ext' fun a b => ?_
  have h := congrArg ((LinearMap.mul' k H).rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mulLeft k a ∘ₗ g') (g.rTensor H))
    (sum_tmul_tmul_eq (ℛ k b) (fun i => ℛ k ((ℛ k b).left i)) (fun i => ℛ k ((ℛ k b).right i)))
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.mul'_apply,
    LinearMap.mulLeft_apply] at h
  rw [LinearMap.comp_apply, galoisMap_tmul g' a _ _ _ (ℛ k b).eq, map_sum,
    galoisMap_tmul _ a _ _ _ (ℛ k b).eq]
  refine (Finset.sum_congr rfl fun i _ => galoisMap_tmul g _ _ _ _
    (ℛ k ((ℛ k b).right i)).eq).trans (h.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [(ℛ k ((ℛ k b).left i)).convMul_apply, Finset.mul_sum, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

/-- `galoisMap` of the unit for convolution is the identity. -/
theorem galoisMap_one : galoisMap (1 : WithConv (H →ₗ[k] H)).ofConv = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [galoisMap_tmul _ a _ _ _ (ℛ k b).eq, LinearMap.id_apply]
  simp only [LinearMap.convOne_def, LinearMap.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum, sum_counit_smul]

variable (k H) in
/-- The Galois map `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` of a Hopf algebra, as a linear equivalence; the inverse
is `a ⊗ b ↦ ∑ a S b₁ ⊗ b₂`. -/
noncomputable def galoisEquiv : H ⊗[k] H ≃ₗ[k] H ⊗[k] H :=
  LinearEquiv.ofLinearMap (galoisMap LinearMap.id) (galoisMap (antipode k))
    (by
      rw [galoisMap_comp, LinearMap.antipode_mul_id]
      exact galoisMap_one)
    (by
      rw [galoisMap_comp, LinearMap.id_mul_antipode]
      exact galoisMap_one)

/-- For a linear form `Φ` on `H ⊗ H`, the endomorphism `a ⊗ b ↦ ∑ Φ(a₁ ⊗ b₁) a₂ ⊗ b₂` of
`H ⊗ H`; it is linear in `Φ`. -/
noncomputable def legsMap : Module.Dual k (H ⊗[k] H) →ₗ[k] (H ⊗[k] H →ₗ[k] H ⊗[k] H) where
  toFun Φ := (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ Φ.rTensor (H ⊗[k] H) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ TensorProduct.map comul comul
  map_add' Φ Ψ := by
    simp only [LinearMap.rTensor_add, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c Φ := by
    simp only [LinearMap.rTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply]

/-- The value of `legsMap Φ` on `a ⊗ b` for chosen expressions of `Δ a` and `Δ b`. -/
theorem legsMap_tmul (Φ : Module.Dual k (H ⊗[k] H)) {a b : H} {ι ι' : Type*} (s : Finset ι)
    (l r : ι → H) (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) (t : Finset ι') (l' r' : ι' → H)
    (hb : ∑ j ∈ t, l' j ⊗ₜ[k] r' j = comul b) :
    legsMap Φ (a ⊗ₜ[k] b) = ∑ i ∈ s, ∑ j ∈ t, Φ (l i ⊗ₜ[k] l' j) • (r i ⊗ₜ[k] r' j) := by
  simp [legsMap, ← ha, ← hb, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  exact Finset.sum_comm

/-- `legsMap (ψ ⊗ χ) = evalLeft ψ ⊗ evalLeft χ`. -/
theorem legsMap_dualDistrib (ψ χ : H →ₗ[k] k) :
    legsMap (TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] χ)) =
      TensorProduct.map (evalLeft ψ) (evalLeft χ) := by
  refine TensorProduct.ext' fun a b => ?_
  rw [legsMap_tmul _ _ _ _ (ℛ k a).eq _ _ _ (ℛ k b).eq, TensorProduct.map_tmul,
    evalLeft_eq_sum ψ _ _ _ (ℛ k a).eq, evalLeft_eq_sum χ _ _ _ (ℛ k b).eq,
    TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- The Galois map carries the coaction on `H ⊗ H` to that on the left factor alone:
`galois ∘ legsMap (φ ∘ mul) = (evalLeft φ ⊗ id) ∘ galois`. -/
theorem galoisMap_comp_legsMap (φ : H →ₗ[k] k) :
    galoisMap LinearMap.id ∘ₗ legsMap (φ ∘ₗ LinearMap.mul' k H) =
      (evalLeft φ).rTensor H ∘ₗ galoisMap LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  have hcoassoc := sum_tmul_tmul_eq (ℛ k b) (fun i => ℛ k ((ℛ k b).left i))
    (fun i => ℛ k ((ℛ k b).right i))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, legsMap_tmul _ _ _ _ (ℛ k a).eq _ _ _ (ℛ k b).eq,
    galoisMap_tmul _ a _ _ _ (ℛ k b).eq, map_sum, map_sum]
  have hl : ∀ i ∈ (ℛ k a).index, galoisMap LinearMap.id (∑ j ∈ (ℛ k b).index,
      (φ ∘ₗ LinearMap.mul' k H) ((ℛ k a).left i ⊗ₜ[k] (ℛ k b).left j) •
        ((ℛ k a).right i ⊗ₜ[k] (ℛ k b).right j)) =
      ∑ j ∈ (ℛ k b).index, ∑ m ∈ (ℛ k ((ℛ k b).right j)).index,
        φ ((ℛ k a).left i * (ℛ k b).left j) •
          (((ℛ k a).right i * (ℛ k ((ℛ k b).right j)).left m) ⊗ₜ[k]
            (ℛ k ((ℛ k b).right j)).right m) := by
    intro i _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, galoisMap_tmul _ _ _ _ _ (ℛ k ((ℛ k b).right j)).eq, Finset.smul_sum]
    simp
  have hr : ∀ j ∈ (ℛ k b).index, (evalLeft φ).rTensor H
      ((a * LinearMap.id (R := k) ((ℛ k b).left j)) ⊗ₜ[k] (ℛ k b).right j) =
      ∑ i ∈ (ℛ k a).index, ∑ m ∈ (ℛ k ((ℛ k b).left j)).index,
        φ ((ℛ k a).left i * (ℛ k ((ℛ k b).left j)).left m) •
          (((ℛ k a).right i * (ℛ k ((ℛ k b).left j)).right m) ⊗ₜ[k] (ℛ k b).right j) := by
    intro j _
    have hΔ : ∑ p ∈ (ℛ k a).index ×ˢ (ℛ k ((ℛ k b).left j)).index,
        ((ℛ k a).left p.1 * (ℛ k ((ℛ k b).left j)).left p.2) ⊗ₜ[k]
          ((ℛ k a).right p.1 * (ℛ k ((ℛ k b).left j)).right p.2) =
        comul (R := k) (a * (ℛ k b).left j) := by
      rw [Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k ((ℛ k b).left j)).eq, Finset.sum_mul_sum,
        Finset.sum_product]
      simp
    rw [LinearMap.id_apply, LinearMap.rTensor_tmul, evalLeft_eq_sum φ _ _ _ hΔ,
      Finset.sum_product, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.sum_tmul]
    simp [TensorProduct.smul_tmul']
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg ((TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ
    TensorProduct.map (φ ∘ₗ LinearMap.mulLeft k ((ℛ k a).left i))
      ((LinearMap.mulLeft k ((ℛ k a).right i)).rTensor H)) hcoassoc
  simpa using h.symm

variable [Module.Free k H] [Module.Finite k H]

variable (k H) in
/-- The *regular element*: the `x ∈ H` with `φ x = tr (evalLeft φ)` for every linear form `φ`. -/
noncomputable def regularElement : H :=
  (Module.evalEquiv k H).symm (LinearMap.trace k H ∘ₗ evalLeft)

/-- The defining property of the regular element. -/
theorem apply_regularElement (φ : H →ₗ[k] k) :
    φ (regularElement k H) = LinearMap.trace k H (evalLeft φ) :=
  Module.apply_evalEquiv_symm_apply k H φ (LinearMap.trace k H ∘ₗ evalLeft)

/-- `x * x = rank H • x` for the regular element `x`. -/
theorem regularElement_mul_self :
    regularElement k H * regularElement k H = (Module.finrank k H : k) • regularElement k H := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  have hΦ : ∀ Φ : Module.Dual k (H ⊗[k] H),
      Φ (regularElement k H ⊗ₜ[k] regularElement k H) =
        LinearMap.trace k (H ⊗[k] H) (legsMap Φ) := by
    intro Φ
    obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k H H).surjective Φ
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul ψ χ =>
      change TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] χ) _ =
        LinearMap.trace k _ (legsMap (TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] χ)))
      rw [legsMap_dualDistrib, LinearMap.trace_tensorProduct', TensorProduct.dualDistrib_apply,
        apply_regularElement, apply_regularElement]
  have h := hΦ (φ ∘ₗ LinearMap.mul' k H)
  have hconj : (galoisEquiv k H).conj (legsMap (φ ∘ₗ LinearMap.mul' k H)) =
      (evalLeft φ).rTensor H := by
    rw [LinearEquiv.conj_apply]
    change (galoisMap LinearMap.id ∘ₗ legsMap _) ∘ₗ (galoisEquiv k H).symm.toLinearMap = _
    rw [galoisMap_comp_legsMap, LinearMap.comp_assoc]
    change _ ∘ₗ ((galoisEquiv k H).toLinearMap ∘ₗ (galoisEquiv k H).symm.toLinearMap) = _
    rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      LinearMap.comp_id]
  rw [← LinearMap.trace_conj' (legsMap _) (galoisEquiv k H), hconj, LinearMap.rTensor,
    LinearMap.trace_tensorProduct', LinearMap.trace_id, ← apply_regularElement] at h
  simpa [mul_comm] using h

/-- The square of the antipode fixes the regular element, if the antipode is bijective. -/
theorem antipode_antipode_regularElement (hS : Function.Bijective (antipode k (A := H))) :
    antipode k (antipode k (regularElement k H)) = regularElement k H := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  let T : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k ∘ₗ antipode k) (hS.comp hS)
  have h : T.conj (evalLeft (φ ∘ₗ antipode k ∘ₗ antipode k)) = evalLeft φ := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := T.surjective y
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (evalLeft_antipode_antipode φ x).symm
  change (φ ∘ₗ antipode k ∘ₗ antipode k) (regularElement k H) = φ (regularElement k H)
  rw [apply_regularElement, apply_regularElement, ← h, LinearMap.trace_conj']

end Hopf
