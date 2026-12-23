/-
The hexagon identities for the braiding of modules over an algebra with an associator.
-/
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.TensorSwap

/-!
# Hexagon identities for the braiding of modules, with an associator

Let `A` be an algebra over `k` with an algebra map `Δ : A → A ⊗ A`, so that `A` acts on the
tensor product of two modules through `Δ`, an element `Φ` of `(A ⊗ A) ⊗ A` and a two-tensor
`R`. For modules `U`, `V`, `W` the element `Φ` acts on `(U ⊗ V) ⊗ W`; followed by the
reassociation it is the associativity constraint `a : (U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)`. The braiding
`c : V ⊗ W → W ⊗ V` is the action of `R` followed by the flip (`Hopf.braidMap`).

This file shows that the identity `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ̄₁₃₂ R₂₃ Φ` in `(A ⊗ A) ⊗ A` gives
`c_{U ⊗ V, W} = a_{W,U,V} ∘ (c_{U,W} ⊗ id) ∘ ā_{U,W,V} ∘ (id ⊗ c_{V,W}) ∘ a_{U,V,W}`
(`Hopf.braidMap_comp_comul_left`), and that `(id ⊗ Δ)(R) = Φ̄₂₃₁ R₁₃ Φ₂₁₃ R₁₂ Φ̄` gives
`c_{U, V ⊗ W} = ā_{V,W,U} ∘ (id ⊗ c_{U,W}) ∘ a_{V,U,W} ∘ (c_{U,V} ⊗ id) ∘ ā_{U,V,W}`
(`Hopf.braidMap_comp_comul_right`), where `ā` is built from `Φ̄` as `a` is from `Φ`, in the
other direction. For `Φ̄ = Φ⁻¹` these are the two hexagon identities of a braiding.
-/

open TensorProduct

namespace Hopf

variable {k A U V W : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The composite `(c_{U,W} ⊗ id) ∘ Z ∘ (id ⊗ c_{V,W})` of braidings attached to two-tensors `X`
and `Y`, with the action of a three-tensor `Z` on `(U ⊗ W) ⊗ V` in between, is the action of
`X₁₃ Z₁₃₂ Y₂₃` on `(U ⊗ V) ⊗ W` followed by the flip. -/
theorem braidMap_rTensor_comp_extTensorRep_comp_lTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A)
    (Z : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braidMap X ρ τ).rTensor V ∘ₗ
        extTensorRep (extTensorRep ρ τ) σ Z ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braidMap Y σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ
          (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) X * swapLast k A Z *
            Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [braidMap_zero]
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, mul_add, add_mul, hx, hy]
      | tmul z e =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, LinearMap.comp_add,
            mul_add, add_mul, hx, hy]
        | tmul f g =>
          ext u v w
          simp [braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The action of a three-tensor `x` on `(W ⊗ U) ⊗ V`, carried to `W ⊗ (U ⊗ V)` and then
along the flip to `(U ⊗ V) ⊗ W`, is the action of `x₃₁₂` there. -/
theorem assoc_comp_extTensorRep_comp_assoc_symm_comp_comm (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (x : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k W U V).toLinearMap ∘ₗ extTensorRep (extTensorRep τ ρ) σ x ∘ₗ
        (TensorProduct.assoc k W U V).symm.toLinearMap ∘ₗ
          (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap =
      (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (swapLast k A (swapFirst k A x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul z c =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    | tmul a b =>
      ext u v w
      simp [Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The action of a two-tensor on `(U ⊗ V) ⊗ W`, where `A` acts on `U ⊗ V` through an algebra
map `Δ : A → A ⊗ A`, is the action of its image under `Δ ⊗ id`. -/
theorem extTensorRep_comp_comul_left (Δ : A →ₐ[k] A ⊗[k] A) (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    extTensorRep ((extTensorRep ρ σ).comp Δ) τ X =
      extTensorRep (extTensorRep ρ σ) τ (Algebra.TensorProduct.map Δ (AlgHom.id k A) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The first hexagon identity for the braiding of modules, with an associator: if
`(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ̄₁₃₂ R₂₃ Φ`, then
`c_{U ⊗ V, W} = a_{W,U,V} ∘ (c_{U,W} ⊗ id_V) ∘ ā_{U,W,V} ∘ (id_U ⊗ c_{V,W}) ∘ a_{U,V,W}`, where
`a_{U,V,W} : (U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` is the action of `Φ` followed by the reassociation and
`ā_{U,W,V} : U ⊗ (W ⊗ V) → (U ⊗ W) ⊗ V` is the reassociation followed by the action of `Φ̄`. -/
theorem braidMap_comp_comul_left (Δ : A →ₐ[k] A ⊗[k] A) (Φ Φ' : (A ⊗[k] A) ⊗[k] A)
    (R : A ⊗[k] A)
    (h : Algebra.TensorProduct.map Δ (AlgHom.id k A) R =
      swapLast k A (swapFirst k A Φ) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * swapLast k A Φ' *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * Φ)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R ((extTensorRep ρ σ).comp Δ) τ =
      ((TensorProduct.assoc k W U V).toLinearMap ∘ₗ extTensorRep (extTensorRep τ ρ) σ Φ) ∘ₗ
        (braidMap R ρ τ).rTensor V ∘ₗ
        (extTensorRep (extTensorRep ρ τ) σ Φ' ∘ₗ
          (TensorProduct.assoc k U W V).symm.toLinearMap) ∘ₗ
        (braidMap R σ τ).lTensor U ∘ₗ
        ((TensorProduct.assoc k U V W).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ Φ) := by
  have h1 := braidMap_rTensor_comp_extTensorRep_comp_lTensor ρ σ τ R R Φ'
  have h2 := assoc_comp_extTensorRep_comp_assoc_symm_comp_comm ρ σ τ Φ
  calc braidMap R ((extTensorRep ρ σ).comp Δ) τ
      = (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
          extTensorRep (extTensorRep ρ σ) τ (swapLast k A (swapFirst k A Φ)) ∘ₗ
          extTensorRep (extTensorRep ρ σ) τ
            (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) R * swapLast k A Φ' *
            Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) R) ∘ₗ extTensorRep (extTensorRep ρ σ) τ Φ := by
        rw [braidMap, extTensorRep_comp_comul_left, h, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
        simp only [mul_assoc]
    _ = _ := by
        refine LinearMap.ext fun x => ?_
        have e1 := LinearMap.congr_fun h1 (extTensorRep (extTensorRep ρ σ) τ Φ x)
        have e2 := LinearMap.congr_fun h2
          (extTensorRep (extTensorRep ρ σ) τ
            (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) R * swapLast k A Φ' *
            Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) R) (extTensorRep (extTensorRep ρ σ) τ Φ x))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2 ⊢
        rw [← e2, ← e1, LinearEquiv.symm_apply_apply]

/-- The composite `(id ⊗ c_{U,W}) ∘ Z ∘ (c_{U,V} ⊗ id)` of braidings attached to two-tensors `X`
and `Y`, with the action of a three-tensor `Z` on `(V ⊗ U) ⊗ W` in between, is the action of
`X₁₃ Z₂₁₃ Y₁₂` on `(U ⊗ V) ⊗ W` followed by the cyclic exchange to `(V ⊗ W) ⊗ U`. -/
theorem braidMap_lTensor_comp_extTensorRep_comp_rTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A)
    (Z : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braidMap X ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ extTensorRep (extTensorRep σ ρ) τ Z ∘ₗ
          (braidMap Y ρ σ).rTensor W =
      (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ
          (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k A) X * swapFirst k A Z *
            (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [braidMap_zero]
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.comp_add, map_add, mul_add,
        hx, hy]
    | tmul c d =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, mul_add, add_mul, hx, hy]
      | tmul z e =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, LinearMap.comp_add,
            mul_add, add_mul, hx, hy]
        | tmul f g =>
          ext u v w
          simp [braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The action of a three-tensor `x` on `(V ⊗ W) ⊗ U`, after the cyclic exchange from
`(U ⊗ V) ⊗ W`, is the action of `x₂₃₁` there. -/
theorem extTensorRep_comp_comm_comp_assoc (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (x : (A ⊗[k] A) ⊗[k] A) :
    extTensorRep (extTensorRep σ τ) ρ x ∘ₗ (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (swapFirst k A (swapLast k A x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul z c =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    | tmul a b =>
      ext u v w
      simp [Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The action of a two-tensor on `U ⊗ (V ⊗ W)`, where `A` acts on `V ⊗ W` through an algebra
map `Δ : A → A ⊗ A`, is the action of its image under `id ⊗ Δ` on `(U ⊗ V) ⊗ W`. -/
theorem extTensorRep_comp_comul_right (Δ : A →ₐ[k] A ⊗[k] A) (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    extTensorRep ρ ((extTensorRep σ τ).comp Δ) X ∘ₗ (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.assoc k U V W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (comulLast A Δ X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul a b =>
    rw [comulLast_tmul, extTensorRep_tmul, AlgHom.comp_apply]
    generalize Δ b = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, TensorProduct.map_add_right,
        LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The second hexagon identity for the braiding of modules, with an associator: if
`(id ⊗ Δ)(R) = Φ̄₂₃₁ R₁₃ Φ₂₁₃ R₁₂ Φ̄`, then
`c_{U, V ⊗ W} = ā_{V,W,U} ∘ (id_V ⊗ c_{U,W}) ∘ a_{V,U,W} ∘ (c_{U,V} ⊗ id_W) ∘ ā_{U,V,W}`, where
`a_{V,U,W} : (V ⊗ U) ⊗ W → V ⊗ (U ⊗ W)` is the action of `Φ` followed by the reassociation and
`ā_{U,V,W} : U ⊗ (V ⊗ W) → (U ⊗ V) ⊗ W` is the reassociation followed by the action of `Φ̄`. -/
theorem braidMap_comp_comul_right (Δ : A →ₐ[k] A ⊗[k] A) (Φ Φ' : (A ⊗[k] A) ⊗[k] A)
    (R : A ⊗[k] A)
    (h : comulLast A Δ R =
      swapFirst k A (swapLast k A Φ') *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * swapFirst k A Φ *
        (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) R * Φ')
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R ρ ((extTensorRep σ τ).comp Δ) =
      (extTensorRep (extTensorRep σ τ) ρ Φ' ∘ₗ
          (TensorProduct.assoc k V W U).symm.toLinearMap) ∘ₗ
        (braidMap R ρ τ).lTensor V ∘ₗ
        ((TensorProduct.assoc k V U W).toLinearMap ∘ₗ extTensorRep (extTensorRep σ ρ) τ Φ) ∘ₗ
        (braidMap R ρ σ).rTensor W ∘ₗ
        (extTensorRep (extTensorRep ρ σ) τ Φ' ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (TensorProduct.assoc k U V W).surjective x
  have e0 := LinearMap.congr_fun (extTensorRep_comp_comul_right Δ ρ σ τ R) y
  have e1 := LinearMap.congr_fun (braidMap_lTensor_comp_extTensorRep_comp_rTensor ρ σ τ R R Φ)
    (extTensorRep (extTensorRep ρ σ) τ Φ' y)
  have e2 := LinearMap.congr_fun (extTensorRep_comp_comm_comp_assoc ρ σ τ Φ')
    (extTensorRep (extTensorRep ρ σ) τ
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * swapFirst k A Φ *
        (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) R)
      (extTensorRep (extTensorRep ρ σ) τ Φ' y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e0 e1 e2 ⊢
  rw [LinearEquiv.symm_apply_apply, e1, e2, braidMap, LinearMap.comp_apply, e0, h,
    LinearEquiv.coe_coe]
  simp only [mul_assoc, map_mul, Module.End.mul_apply]

end Hopf
