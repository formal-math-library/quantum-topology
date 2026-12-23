import Canon.Lemmas.FurtherNotions.FermionTwist.FlatTwist
import Canon.Lemmas.FurtherNotions.FermionTwist.Powers.TensorSystem

/-!
# Tensor products of twists given on fibres

## Main definitions

* `FurtherNotions.FlatTwist.tensor T T'`: the tensor product of two twists.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

/-- The tensor product of two twists given on fibres. -/
def tensor (T T' : FlatTwist.{u}) : FlatTwist.{u} where
  obj B := (T.obj B).tensor (T'.obj B)
  map h := (T.map h).tensor (T'.map h)
  bijective_map h t := Map.bijective_tensor (T.bijective_map h t) (T'.bijective_map h t)
  map_comp hφ hψ h t := Map.tensor_comp (T.map_comp hφ hψ h t) (T'.map_comp hφ hψ h t)
  map_flip h s := Map.tensor_parity (T.map_flip h s) (T'.map_flip h s)
  glue g := (T.glue g).tensor (T'.glue g)
  surjective_glue g s := Mul.surjective_tensor (T.surjective_glue g s) (T'.surjective_glue g s)
  ker_glue g s := Mul.ker_tensor (T.parity_one _ s) (T'.parity_one _ s) (T.glue_one _ s)
    (T.one_glue _ s) (T'.glue_one _ s) (T'.one_glue _ s) (T.surjective_glue g s)
    (T'.surjective_glue g s) (T.ker_glue g s) (T'.ker_glue g s)
  glue_assoc a b c d h h' h'' s x y z := (Mul.tensor_assoc
    (fun z y x => (T.glue_assoc a b c d h h' h'' s x y z).symm)
    (fun z y x => (T'.glue_assoc a b c d h h' h'' s x y z).symm) z y x).symm
  map_glue g' g h₁ h₂ h e e' t := map_signedTensor (T.map_glue g' g h₁ h₂ h e e' t)
    (T'.map_glue g' g h₁ h₂ h e e' t) ((T.map h₁).app_parity t) ((T'.map h₂).app_parity t)
  one Y := (tmul (T.obj Y.refl) (T'.obj Y.refl)).onFlat (T.one Y) (T'.one Y)
  map_one h t := congrArg₂ (· ⊗ₜ[ℝ] ·) (T.map_one h t) (T'.map_one h t)
  one_glue B s := Mul.unit_tensor (T'.parity_one _ s) (T.one_glue B s) (T'.one_glue B s)
  glue_one B s := Mul.tensor_unit (T.parity_one _ s) (T.glue_one B s) (T'.glue_one B s)
  union w := (T.union w).tensor (T'.union w)
  isTensorProduct_union w s := Mul.isTensorProduct_tensor (T.isTensorProduct_union w s)
    (T'.isTensorProduct_union w s)
  union_comm w w' s _ _ _ _ := Mul.tensor_comm (T.union_comm w w' s) (T'.union_comm w w' s)
  union_assoc a b c d h h' h'' s := Mul.tensor_assoc (T.union_assoc a b c d h h' h'' s)
    (T'.union_assoc a b c d h h' h'' s)
  map_union w' w hφ hψ hχ h h' t := map_signedTensor (T.map_union w' w hφ hψ hχ h h' t)
    (T'.map_union w' w hφ hψ hχ h h' t) ((T.map hψ).app_parity t) ((T'.map hφ).app_parity t)
  glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ s := Mul.tensor_exchange
    (T.glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ s) (T'.glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ s)
  existsUnique_smul_one h s := existsUnique_smul_tmul (T.existsUnique_smul_one h s)
    (T'.existsUnique_smul_one h s)
  one_union w h hY s := Map.tensor_unit (T'.parity_one _ s) (T.one_union w h hY s)
    (T'.one_union w h hY s)

end FurtherNotions.FlatTwist

end
