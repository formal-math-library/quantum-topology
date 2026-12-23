/-
The internal hom into a tensor product.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.InjectiveModule
import Mathlib.LinearAlgebra.Contraction

/-!
# The internal hom into a tensor product

For a finite-dimensional module `X` of a Hopf algebra the modules `L ⊗ Hom(X, W)` and
`Hom(X, L ⊗ W)` are isomorphic.

## Main definitions

* `GarsideBaxter.FiniteGeneration.homTensorIso`: the isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Bialgebra
open Coalgebra (comul)
open HopfAlgebra (antipode)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The linear map `l ⊗ f ↦ (x ↦ l ⊗ f x)` as a bijection. -/
abbrev homTensorEquiv (L X W : ModuleCat.{u} H) [FiniteDimensional k X] :
    L ⊗[k] homObj k X W ≃ₗ[k] (X →ₗ[k] L ⊗[k] W) :=
  (TensorProduct.congr (LinearEquiv.refl k L) (homObjEquiv X W)).trans
    (lTensorHomEquivHomLTensor k X L W)

/-- The bijection commutes with the action of `H`, by coassociativity. -/
theorem homTensorEquiv_tensorRep (L X W : ModuleCat.{u} H) [FiniteDimensional k X] (a : H)
    (z : L ⊗[k] homObj k X W) :
    (tensorObjEquiv k L W).symm.toLinearMap ∘ₗ homTensorEquiv (k := k) L X W
        (Hopf.tensorRep (moduleRep L) (moduleRep (homObj k X W)) a z) =
      homObjEquiv X (tensorObj k L W) (a • (homObjEquiv X (tensorObj k L W)).symm
        ((tensorObjEquiv k L W).symm.toLinearMap ∘ₗ homTensorEquiv L X W z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.comp_add, smul_add, hz, hz']
  | tmul l f =>
    refine LinearMap.ext fun x => ?_
    rw [homObjEquiv_smul, LinearEquiv.apply_symm_apply]
    set g := homObjEquiv X W f with hg
    let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] L ⊗[k] W :=
      TensorProduct.map (LinearMap.toSpanSingleton H L l |>.restrictScalars k)
        (LinearMap.applyₗ (R := k) x ∘ₗ LinearMap.applyₗ (R := k) g ∘ₗ homTwist X W)
    have key₁ : ∀ t : H ⊗[k] H, homTensorEquiv (k := k) L X W
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := L) (N := homObj k X W)
            (Algebra.TensorProduct.map (moduleRep L) (moduleRep (homObj k X W)) t) (l ⊗ₜ f)) x =
        Ψ (comul.lTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | tmul b c =>
        simp [Ψ, homTensorEquiv, moduleRep, Module.endTensorEndAlgHom_apply, hg, homObjEquiv_smul,
          LinearMap.toSpanSingleton_apply]
    have key₂ : ∀ t : H ⊗[k] H, homTwist X (tensorObj k L W) t
          ((tensorObjEquiv k L W).symm.toLinearMap ∘ₗ homTensorEquiv L X W (l ⊗ₜ f)) x =
        (tensorObjEquiv k L W).symm
          (Ψ (_root_.TensorProduct.assoc k H H H (comul.rTensor H t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | tmul c d =>
        have key₃ : ∀ s : H ⊗[k] H,
            Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := L) (N := W)
              (Algebra.TensorProduct.map (moduleRep L) (moduleRep W) s)
              (l ⊗ₜ[k] g (antipode k d • x)) =
            Ψ (_root_.TensorProduct.assoc k H H H (s ⊗ₜ[k] d)) := by
          intro s
          induction s using TensorProduct.induction_on with
          | zero => simp
          | add s s' h h' => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, h, h']
          | tmul b e =>
            simp [Ψ, moduleRep, Module.endTensorEndAlgHom_apply, homTwist_tmul_apply,
              LinearMap.toSpanSingleton_apply]
        rw [homTwist_tmul_apply, LinearMap.rTensor_tmul, ← key₃]
        simp [homTensorEquiv, hg]
        rfl
    refine (congrArg (tensorObjEquiv k L W).symm (key₁ (comul a))).trans ?_
    rw [← Coalgebra.coassoc_apply]
    exact (key₂ (comul a)).symm

variable (k) in
/-- **`L ⊗ Hom(X, W) ≅ Hom(X, L ⊗ W)`** for a finite-dimensional `X`. -/
def homTensorIso (L X W : ModuleCat.{u} H) [FiniteDimensional k X] :
    (tensorRightFunctor k (homObj k X W)).obj L ≅
      homObj k X ((tensorRightFunctor k W).obj L) :=
  let e : TensorCarrier k L (homObj k X W) ≃ₗ[H] homObj k X (tensorObj k L W) :=
    { ((homTensorEquiv (k := k) L X W).trans
        (((LinearEquiv.refl k X).arrowCongr (tensorObjEquiv k L W).symm).trans
          (homObjEquiv X (tensorObj k L W)).symm)).toAddEquiv with
      map_smul' := fun a z => (homObjEquiv (k := k) X (tensorObj k L W)).injective
        (homTensorEquiv_tensorRep (k := k) L X W a z) }
  e.toModuleIso

end GarsideBaxter.FiniteGeneration
