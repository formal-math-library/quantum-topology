/-
Extension of 1-morphisms at the unit to module transformations out of the regular module.
-/
import Canon.HigherFusion.FusionTwo.ModuleUnitor
import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.FreeMap
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.RegularUnit

/-!
# Module transformations out of the regular module

For module 2-functors `F` and `G` out of the regular module, every 1-morphism between their
values at the unit is isomorphic to the component of a module transformation: both are free on
their values at the unit, and free module 2-functors are functorial in the object.

* `HigherFusion.ModuleTwoFunctor.exists_free_equivalence`: freeness.
* `HigherFusion.ModuleTwoFunctor.exists_app_unit_iso`: the extension.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

open ActionData ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} (B : ModuleTwoCategory MC N)

namespace ModuleTwoCategory

/-- Every 1-morphism between objects acted on by the unit is isomorphic to the action on one. -/
theorem exists_actHom_unit_iso {n n' : N}
    (h : B.actObj MC.tensorUnit.unit n ⟶ B.actObj MC.tensorUnit.unit n') :
    ∃ g : n ⟶ n', Nonempty (B.actHom (𝟙 MC.tensorUnit.unit) g ≅ h) := by
  obtain ⟨v, ⟨η⟩, -⟩ := Bicategory.isEquivalence_app B.unit n
  obtain ⟨v', ⟨η'⟩, -⟩ := Bicategory.isEquivalence_app B.unit n'
  refine ⟨v ≫ h ≫ B.unitApp n', ⟨?_⟩⟩
  exact (ρ_ _).symm ≪≫ whiskerLeftIso _ η' ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (B.unitNat (v ≫ h ≫ B.unitApp n') ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso η.symm _ ≪≫ λ_ _) v' ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso h η'.symm ≪≫ ρ_ h

end ModuleTwoCategory

namespace ModuleTwoFunctor

variable {B}

/-- The components of an equivalence of module 2-functors are equivalences. -/
theorem isEquivalence_trans_app {F G : ModuleTwoFunctor A B} {θ : F ⟶ G}
    (h : Bicategory.IsEquivalence θ) (m : M) : Bicategory.IsEquivalence (θ.trans.app m) := by
  obtain ⟨φ, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨φ.trans.app m,
    ⟨Reduction.modAppIso ⟨η.hom.1, η.inv.1, congrArg Subtype.val η.hom_inv_id,
      congrArg Subtype.val η.inv_hom_id⟩ m⟩,
    ⟨Reduction.modAppIso ⟨ε.hom.1, ε.inv.1, congrArg Subtype.val ε.hom_inv_id,
      congrArg Subtype.val ε.inv_hom_id⟩ m⟩⟩

variable {F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}

/-- A module 2-functor out of the regular module is the free one at its value at the unit. -/
theorem exists_free_equivalence (F : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B) :
    ∃ Γ : B.freeFunctor (F.obj MC.tensorUnit.unit) ⟶ F, Bicategory.IsEquivalence Γ := by
  obtain ⟨e, happ, -⟩ := exists_freeFunctor_unit_to_id MC
  refine ⟨F.evalHom MC.tensorUnit.unit ≫ Transformation.postWhisker e F ≫
    leftUnitTransformation F, ModuleTwoFunctor.isEquivalence_of_app _ fun c => ?_⟩
  refine IsEquivalence.comp (F.isEquivalence_χApp c _)
    (IsEquivalence.comp (Bicategory.isEquivalence_map F.toPseudofunctor ?_)
      (Bicategory.isEquivalence_id _))
  rw [happ]
  exact Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor c

/-- **1-morphisms at the unit extend to module transformations.** -/
theorem exists_app_unit_iso (g : F.obj MC.tensorUnit.unit ⟶ G.obj MC.tensorUnit.unit) :
    ∃ θ : F ⟶ G, Nonempty (θ.trans.app MC.tensorUnit.unit ≅ g) := by
  obtain ⟨Γ, hΓ⟩ := exists_free_equivalence F
  obtain ⟨Δ, hΔ⟩ := exists_free_equivalence G
  obtain ⟨r, -, ⟨j⟩⟩ := isEquivalence_trans_app hΔ MC.tensorUnit.unit
  obtain ⟨φ, -, ⟨ε⟩⟩ := hΓ
  let u := MC.tensorUnit.unit
  obtain ⟨g', ⟨k⟩⟩ := B.exists_actHom_unit_iso (Γ.trans.app u ≫ g ≫ r)
  let ε₀ : φ.trans.app u ≫ Γ.trans.app u ≅ 𝟙 (F.obj u) :=
    Reduction.modAppIso ⟨ε.hom.1, ε.inv.1, congrArg Subtype.val ε.hom_inv_id,
      congrArg Subtype.val ε.inv_hom_id⟩ u
  exact ⟨φ ≫ B.freeMap g' ≫ Δ,
    ⟨whiskerLeftIso (φ.trans.app u) (whiskerRightIso k (Δ.trans.app u) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (Γ.trans.app u) (α_ _ _ _ ≪≫ whiskerLeftIso g j ≪≫ ρ_ g)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ε₀ g ≪≫ λ_ g⟩⟩

end ModuleTwoFunctor

end HigherFusion
