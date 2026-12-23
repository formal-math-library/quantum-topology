import Mathlib.LinearAlgebra.TensorProduct.Associator

open scoped TensorProduct

namespace TensorProduct

variable {K : Type*} [CommRing K]

/-- The middle exchange `(A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D)` commutes with the flips. -/
theorem tensorTensorTensorComm_comp_map_comm (A B C D : Type*) [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D] :
    (TensorProduct.tensorTensorTensorComm K B A D C).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm K A B).toLinearMap
          (TensorProduct.comm K C D).toLinearMap =
      (TensorProduct.comm K (A ⊗[K] C) (B ⊗[K] D)).toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm K A B C D).toLinearMap := by
  refine TensorProduct.ext_fourfold' fun a b c d => ?_
  simp

/-- The left side of the associativity law for a tensor product of two identifications,
written as one fixed map after the two associativity composites. -/
theorem tensorTensorTensorComm_assoc_left {L L' A A' B B' C C' P P' : Type*} [AddCommGroup L] [Module K L]
    [AddCommGroup L'] [Module K L'] [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
    [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B'] [AddCommGroup C] [Module K C]
    [AddCommGroup C'] [Module K C'] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
    (f : A →ₗ[K] B ⊗[K] C) (f' : A' →ₗ[K] B' ⊗[K] C') (g : L →ₗ[K] A ⊗[K] P)
    (g' : L' →ₗ[K] A' ⊗[K] P') :
    (TensorProduct.assoc K (B ⊗[K] B') (C ⊗[K] C') (P ⊗[K] P')).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.tensorTensorTensorComm K B C B' C').toLinearMap ∘ₗ
          TensorProduct.map f f') LinearMap.id ∘ₗ
        (TensorProduct.tensorTensorTensorComm K A P A' P').toLinearMap ∘ₗ TensorProduct.map g g' =
      TensorProduct.map LinearMap.id
          (TensorProduct.tensorTensorTensorComm K C P C' P').toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm K B (C ⊗[K] P) B' (C' ⊗[K] P')).toLinearMap ∘ₗ
          TensorProduct.map
            ((TensorProduct.assoc K B C P).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id ∘ₗ g)
            ((TensorProduct.assoc K B' C' P').toLinearMap ∘ₗ TensorProduct.map f' LinearMap.id ∘ₗ
              g') := by
  refine TensorProduct.ext' fun l l' => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul]
  generalize g l = s
  generalize g' l' = s'
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul a p =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul a' p' =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.id_apply, LinearMap.coe_comp,
        Function.comp_apply]
      generalize f a = u
      generalize f' a' = u'
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul b c =>
        induction u' using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
            h₁, h₂]
        | tmul b' c' => simp

/-- The right side of the associativity law for a tensor product of two identifications,
written as the same fixed map after the two composites. -/
theorem tensorTensorTensorComm_assoc_right {L L' B B' C C' P P' Y Y' : Type*} [AddCommGroup L] [Module K L]
    [AddCommGroup L'] [Module K L'] [AddCommGroup Y] [Module K Y] [AddCommGroup Y'] [Module K Y']
    [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B'] [AddCommGroup C] [Module K C]
    [AddCommGroup C'] [Module K C'] [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
    (h : Y →ₗ[K] C ⊗[K] P) (h' : Y' →ₗ[K] C' ⊗[K] P') (k : L →ₗ[K] B ⊗[K] Y)
    (k' : L' →ₗ[K] B' ⊗[K] Y') :
    TensorProduct.map LinearMap.id
        ((TensorProduct.tensorTensorTensorComm K C P C' P').toLinearMap ∘ₗ
          TensorProduct.map h h') ∘ₗ
        (TensorProduct.tensorTensorTensorComm K B Y B' Y').toLinearMap ∘ₗ TensorProduct.map k k' =
      TensorProduct.map LinearMap.id
          (TensorProduct.tensorTensorTensorComm K C P C' P').toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm K B (C ⊗[K] P) B' (C' ⊗[K] P')).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map LinearMap.id h ∘ₗ k)
            (TensorProduct.map LinearMap.id h' ∘ₗ k') := by
  refine TensorProduct.ext' fun l l' => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul]
  generalize k l = s
  generalize k' l' = s'
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul b y =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul b' y' => simp

end TensorProduct
