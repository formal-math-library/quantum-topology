/-
The Drinfeld element of a two-tensor acting on a representation and its double dual.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.RepCoevaluation

/-!
# The Drinfeld morphism of a representation

Let `A` be a Hopf algebra over a field `k`, `X = ∑ α ⊗ β` a two-tensor of `A` and `ρ` a
representation of `A` on `V`. Braiding `V` with its dual by `X`, `x ⊗ φ ↦ ∑ β φ ⊗ α x`, and
evaluating gives `φ (u x)` for the Drinfeld element `u = ∑ S(β) α` of `X`
(`Hopf.contractLeft_comp_comm_comp_extTensorRep_dualRep`). Hence, for finite-dimensional `V`,
the composite

`V → V ⊗ (V* ⊗ V**) → (V ⊗ V*) ⊗ V** → (V* ⊗ V) ⊗ V** → V**`

of the coevaluation of `V*`, the braiding and the evaluation of `V`, which is the Drinfeld
morphism of `V` in the category of representations, is the action of `u` followed by the
canonical map into the double dual
(`Hopf.lid_comp_map_contractLeft_comp_map_comm_comp_extTensorRep`).
-/

open TensorProduct

namespace Hopf

section

variable {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]

/-- Braiding `V ⊗ V* → V* ⊗ V` by a two-tensor `X` and then evaluating is evaluating after the
action of the Drinfeld element of `X` on `V`: `∑ (β φ)(α x) = φ (S(β) α x)`. -/
theorem contractLeft_comp_comm_comp_extTensorRep_dualRep (ρ : A →ₐ[k] Module.End k V)
    (X : A ⊗[k] A) :
    contractLeft k V ∘ₗ ((TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ
        extTensorRep ρ (dualRep ρ) X) =
      contractLeft k V ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ
        TensorProduct.map (ρ (drinfeldElement k X)) LinearMap.id := by
  induction X using TensorProduct.induction_on with
  | zero => simp [drinfeldElement]
  | add x y hx hy =>
    have h : drinfeldElement k (x + y) = drinfeldElement k x + drinfeldElement k y := by
      simp [drinfeldElement]
    rw [map_add, h, map_add, LinearMap.comp_add, LinearMap.comp_add, hx, hy,
      TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.comp_add]
  | tmul a b =>
    ext x φ
    simp [drinfeldElement]

/-- The composite `V → V ⊗ (V* ⊗ V**) → (V ⊗ V*) ⊗ V** → (V* ⊗ V) ⊗ V** → V**` of the
coevaluation of `V*`, the braiding of `V` and `V*` by a two-tensor `X`, and the evaluation of
`V`, is the action of the Drinfeld element of `X` followed by the canonical map from `V` to
its double dual. -/
theorem lid_comp_map_contractLeft_comp_map_comm_comp_extTensorRep [FiniteDimensional k V]
    (ρ : A →ₐ[k] Module.End k V) (X : A ⊗[k] A) :
    (((((TensorProduct.lid k (Module.Dual k (Module.Dual k V))).toLinearMap ∘ₗ
        TensorProduct.map (contractLeft k V) LinearMap.id) ∘ₗ
        TensorProduct.map ((TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ
          extTensorRep ρ (dualRep ρ) X) LinearMap.id) ∘ₗ
        (TensorProduct.assoc k V (Module.Dual k V)
          (Module.Dual k (Module.Dual k V))).symm.toLinearMap) ∘ₗ
        TensorProduct.map LinearMap.id (coevaluation k (Module.Dual k V))) ∘ₗ
        (TensorProduct.rid k V).symm.toLinearMap =
      Module.Dual.eval k V ∘ₗ ρ (drinfeldElement k X) := by
  have hA := contractLeft_comp_comm_comp_extTensorRep_dualRep ρ X
  have key : ∀ (y : V) (c : Module.Dual k V ⊗[k] Module.Dual k (Module.Dual k V)),
      TensorProduct.map (contractLeft k V ∘ₗ
          ((TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ
            extTensorRep ρ (dualRep ρ) X)) LinearMap.id
          ((TensorProduct.assoc k V (Module.Dual k V)
            (Module.Dual k (Module.Dual k V))).symm (y ⊗ₜ[k] c)) =
        (contractLeft k (Module.Dual k V)).rTensor (Module.Dual k (Module.Dual k V))
          ((TensorProduct.assoc k (Module.Dual k (Module.Dual k V)) (Module.Dual k V)
            (Module.Dual k (Module.Dual k V))).symm
              (Module.Dual.eval k V (ρ (drinfeldElement k X) y) ⊗ₜ[k] c)) := by
    intro y c
    rw [hA]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [tmul_add, map_add, hc, hd]
    | tmul φ ξ => simp
  refine LinearMap.ext fun y => ?_
  have hz := LinearMap.congr_fun (contractLeft_assoc_coevaluation k (Module.Dual k V))
    (Module.Dual.eval k V (ρ (drinfeldElement k X) y) ⊗ₜ[k] (1 : k))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, TensorProduct.lid_symm_apply, one_smul] at hz
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  rw [← LinearMap.comp_apply (TensorProduct.map (contractLeft k V) LinearMap.id),
    ← TensorProduct.map_comp, LinearMap.id_comp, key, hz, TensorProduct.lid_tmul, one_smul]

end

end Hopf
