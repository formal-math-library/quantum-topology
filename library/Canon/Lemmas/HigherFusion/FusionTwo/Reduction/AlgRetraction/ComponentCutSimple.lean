/-
The components of a module transformation out of a free module 2-functor after forgetting.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.CutPairScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ForgetModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularEvaluation

/-!
# Components of transformations into the regular module

A module transformation `ν` from `free` followed by forgetting to the identity of the regular
module is at `Y` a compatible equivalence followed by `(𝟙 Y ⊗ g) ≫ r`, where `g` is read off
from `ν` at the unit.

## Main results

* `HigherFusion.Reduction.exists_component_factor`: the factorisation.
* `HigherFusion.Reduction.isCutSimple_component`: the property passes to the components.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a} {η : 𝟙 MC.tensorUnit.unit ⟶ a}
  (free : ModuleTwoFunctor (ModuleTwoCategory.regular MC) (algModule MC μ η))
  (ν : free.comp (forgetModule MC μ η) ⟶ ModuleTwoFunctor.id (ModuleTwoCategory.regular MC))
  {J : (endMonad MC.toTensorAssociator μ η).Alg} {e : free.obj MC.tensorUnit.unit ⟶ J}
  (he : IsEquivalence e) {g : J.obj ⟶ MC.tensorUnit.unit}
  (φ : ν.trans.app MC.tensorUnit.unit ≅ e.1 ≫ g)

include he φ in
/-- Every component factors through a compatible equivalence and `(𝟙 c ⊗ g) ≫ r`. -/
theorem exists_component_factor (c : M) :
    ∃ E : free.obj c ⟶ tensorAlg MC.toTensorAssociator μ η c J, IsEquivalence E ∧
      Nonempty (ν.trans.app c ≅ E.1 ≫ MC.tensorHom (𝟙 c) g ≫ MC.tensorUnit.rApp c) := by
  let U := MC.tensorUnit.unit
  let A := algModule MC μ η
  let R := ModuleTwoCategory.regular MC
  have hX : IsEquivalence (free.χApp c U ≫ free.map (MC.tensorUnit.rApp c)) :=
    IsEquivalence.comp (ModuleTwoFunctor.isEquivalence_χApp free c U)
      (IsEquivalence.map' free.toPseudofunctor (ModuleTwoFunctor.isEquivalence_rApp c))
  obtain ⟨X', ⟨η'⟩, ⟨ε'⟩⟩ := hX
  have h1 : IsEquivalence (A.actHom (𝟙 c) e) :=
    IsEquivalence.map' A.act (f := (𝟙 c ×ₘ e : (c, free.obj U) ⟶ (c, J)))
      (by
        obtain ⟨e', ⟨i₁⟩, ⟨i₂⟩⟩ := he
        exact ⟨𝟙 c ×ₘ e', ⟨Iso.prod (λ_ (𝟙 c)).symm i₁⟩, ⟨Iso.prod (λ_ (𝟙 c)) i₂⟩⟩)
  refine ⟨X' ≫ A.actHom (𝟙 c) e, IsEquivalence.comp
    ⟨_, ⟨ε'.symm⟩, ⟨η'.symm⟩⟩ h1, ⟨?_⟩⟩
  -- the comparison at `(c, U)`, pasted with the square at `rApp c`
  let r := MC.tensorUnit.rApp c
  let κ : (𝟙 (MC.tensorObj c (free.obj U).obj) ≫ (free.χApp c U).1) ≫
      ν.trans.app (MC.tensorObj c U) ≅
      MC.tensorHom (𝟙 c) (ν.trans.app U) ≫ 𝟙 (MC.tensorObj c U) := ν.comparison c U
  let ψ : (free.map r).1 ≫ ν.trans.app c ≅ ν.trans.app (MC.tensorObj c U) ≫ r :=
    ν.trans.naturality r
  let m : MC.tensorHom (𝟙 c) (ν.trans.app U) ≅
      MC.tensorHom (𝟙 c) e.1 ≫ MC.tensorHom (𝟙 c) g :=
    MC.tensor.map₂Iso (Iso.prod (λ_ (𝟙 c)).symm φ) ≪≫
      MC.tensor.mapComp (𝟙 c ×ₘ e.1) (𝟙 c ×ₘ g)
  let ρ' : ((free.χApp c U).1 ≫ (free.map r).1) ≫ ν.trans.app c ≅
      MC.tensorHom (𝟙 c) e.1 ≫ MC.tensorHom (𝟙 c) g ≫ r :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ ψ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerRightIso (λ_ _).symm _ ≪≫ κ ≪≫ ρ_ _ ≪≫ m) r ≪≫ α_ _ _ _
  exact (λ_ _).symm ≪≫ whiskerRightIso (TransMonad.isoVal ε').symm (ν.trans.app c) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso X'.1 ρ' ≪≫ (α_ _ _ _).symm

variable {c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a} (k : Type w₀) [Field k]
  [∀ p q : M, Preadditive (p ⟶ q)] [∀ p q : M, Linear k (p ⟶ q)] [LocallyLinear k M]

include he φ in
/-- The property passes to the component at an augmented object. -/
theorem isCutSimple_component {Y : (endMonad MC.toTensorAssociator μ η).Alg}
    (h : IsCutSimple MC c₀ k (n := tensorAlg MC.toTensorAssociator μ η Y.obj J) (m := Y)
      (MC.tensorHom (𝟙 Y.obj) g ≫ MC.tensorUnit.rApp Y.obj)) :
    IsCutSimple MC c₀ k (n := free.obj Y.obj) (m := Y) (ν.trans.app Y.obj) := by
  obtain ⟨E, ⟨E', ⟨i₁⟩, ⟨i₂⟩⟩, ⟨ψ⟩⟩ := exists_component_factor free ν he φ Y.obj
  exact (h.comp E.2 ⟨E'.1, ⟨TransMonad.isoVal i₁⟩, ⟨TransMonad.isoVal i₂⟩⟩).of_iso ψ.symm

end HigherFusion.Reduction
