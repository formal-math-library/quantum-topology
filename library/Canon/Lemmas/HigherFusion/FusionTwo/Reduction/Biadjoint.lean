/-
Biadjunctions of module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.HigherFusion.FusionTwo.ModuleUnitor
import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModuleAdjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularEvaluation

/-!
# Biadjunctions of module 2-functors

Module transformations `η : 1 ⟶ F G` and `ε : G F ⟶ 1` form a biadjunction when their two zigzags
have equivalences as components; no cell filling a zigzag is part of the data. Biadjunctions
compose, left adjoints of unit and counit give one in the other order, and out of the regular
module a zigzag is an equivalence as soon as it is one at the unit.

* `HigherFusion.ModuleTwoFunctor.IsBiadjunction`: the condition.
* `HigherFusion.ModuleTwoFunctor.IsBiadjunction.comp`,
  `HigherFusion.ModuleTwoFunctor.IsBiadjunction.reverse`: composites and reversal.
* `HigherFusion.ModuleTwoFunctor.isEquivalence_app_of_unit`: testing at the unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- Transformations `η : 1 ⟶ F G` and `ε : G F ⟶ 1` between module 2-functors whose two zigzags
are pointwise equivalences. -/
structure IsBiadjunction {F : ModuleTwoFunctor A B} {G : ModuleTwoFunctor B A}
    (η : ModuleTwoFunctor.id A ⟶ F.comp G) (ε : G.comp F ⟶ ModuleTwoFunctor.id B) : Prop where
  /-- The zigzag at the values of `F`. -/
  zig : ∀ m, IsEquivalence (F.map (η.trans.app m) ≫ ε.trans.app (F.obj m))
  /-- The zigzag at the values of `G`. -/
  zag : ∀ n, IsEquivalence (η.trans.app (G.obj n) ≫ G.map (ε.trans.app n))

variable {F : ModuleTwoFunctor A B} {G : ModuleTwoFunctor B A}
  {F' : ModuleTwoFunctor B D} {G' : ModuleTwoFunctor D B}

/-- The unit of a composite of biadjunctions. -/
abbrev compUnit (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (η' : ModuleTwoFunctor.id B ⟶ F'.comp G') :
    ModuleTwoFunctor.id A ⟶ (F.comp F').comp (G'.comp G) :=
  η ≫ postTransformation (rightUnitTransformationInv F : F ⟶ F.comp (ModuleTwoFunctor.id B)) G ≫
    postTransformation (preTransformation F η') G ≫
    postTransformation (assocTransformationInv F F' G' :
      F.comp (F'.comp G') ⟶ (F.comp F').comp G') G ≫
    (assocTransformation (F.comp F') G' G :
      ((F.comp F').comp G').comp G ⟶ (F.comp F').comp (G'.comp G))

/-- The counit of a composite of biadjunctions. -/
abbrev compCounit (ε : G.comp F ⟶ ModuleTwoFunctor.id B)
    (ε' : G'.comp F' ⟶ ModuleTwoFunctor.id D) :
    (G'.comp G).comp (F.comp F') ⟶ ModuleTwoFunctor.id D :=
  (assocTransformationInv (G'.comp G) F F' :
      (G'.comp G).comp (F.comp F') ⟶ ((G'.comp G).comp F).comp F') ≫
    postTransformation (assocTransformation G' G F :
      (G'.comp G).comp F ⟶ G'.comp (G.comp F)) F' ≫
    postTransformation (preTransformation G' ε) F' ≫
    postTransformation (rightUnitTransformation G' : G'.comp (ModuleTwoFunctor.id B) ⟶ G') F' ≫ ε'

/-- The component of the unit of a composite. -/
def compUnitApp (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (η' : ModuleTwoFunctor.id B ⟶ F'.comp G') (m : M) :
    (compUnit η η').trans.app m ≅ η.trans.app m ≫ G.map (η'.trans.app (F.obj m)) :=
  whiskerLeftIso (η.trans.app m) (whiskerRightIso (G.mapId _) _ ≪≫ λ_ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (G.mapId _) _ ≪≫ λ_ _) ≪≫ ρ_ _)

/-- The component of the counit of a composite. -/
def compCounitApp (ε : G.comp F ⟶ ModuleTwoFunctor.id B)
    (ε' : G'.comp F' ⟶ ModuleTwoFunctor.id D) (x : P) :
    (compCounit ε ε').trans.app x ≅ F'.map (ε.trans.app (G'.obj x)) ≫ ε'.trans.app x :=
  λ_ _ ≪≫ whiskerRightIso (F'.mapId _) _ ≪≫ λ_ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (F'.mapId _) _ ≪≫ λ_ _)

variable {η : ModuleTwoFunctor.id A ⟶ F.comp G} {ε : G.comp F ⟶ ModuleTwoFunctor.id B}
  {η' : ModuleTwoFunctor.id B ⟶ F'.comp G'} {ε' : G'.comp F' ⟶ ModuleTwoFunctor.id D}

/-- Biadjunctions compose. -/
theorem IsBiadjunction.comp (h : IsBiadjunction η ε) (h' : IsBiadjunction η' ε') :
    IsBiadjunction (compUnit η η') (compCounit ε ε') where
  zig m := by
    let y := η'.trans.app (F.obj m)
    let z := F.map (η.trans.app m) ≫ ε.trans.app (F.obj m)
    refine IsEquivalence.of_iso ?_
      ((IsEquivalence.map' F'.toPseudofunctor (h.zig m)).comp (h'.zig (F.obj m)))
    exact (whiskerRightIso ((F.toPseudofunctor.comp F'.toPseudofunctor).map₂Iso
        (compUnitApp η η' m)) _ ≪≫ whiskerLeftIso _ (compCounitApp ε ε' _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((F'.mapComp _ _).symm ≪≫ F'.map₂Iso
        (whiskerRightIso (F.mapComp _ _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (ε.trans.naturality y) ≪≫ (α_ _ _ _).symm) ≪≫
        F'.mapComp z y) _ ≪≫ α_ _ _ _).symm
  zag n := by
    let x := ε.trans.app (G'.obj n)
    refine IsEquivalence.of_iso ?_
      ((h.zag (G'.obj n)).comp (IsEquivalence.map' G.toPseudofunctor (h'.zag n)))
    exact (whiskerRightIso (compUnitApp η η' _) _ ≪≫
      whiskerLeftIso _ ((G'.toPseudofunctor.comp G.toPseudofunctor).map₂Iso
        (compCounitApp ε ε' n)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((G.mapComp _ _).symm ≪≫ G.map₂Iso
        (whiskerLeftIso _ (G'.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (η'.trans.naturality x).symm _ ≪≫ α_ _ _ _) ≪≫
        G.mapComp x _) ≪≫ (α_ _ _ _).symm).symm

/-- The zigzag at the values of `F` as a module transformation. -/
abbrev zigTransformation (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (ε : G.comp F ⟶ ModuleTwoFunctor.id B) : F ⟶ F :=
  (leftUnitTransformationInv F : F ⟶ (ModuleTwoFunctor.id A).comp F) ≫ postTransformation η F ≫
    (assocTransformation F G F : (F.comp G).comp F ⟶ F.comp (G.comp F)) ≫ preTransformation F ε ≫
    (rightUnitTransformation F : F.comp (ModuleTwoFunctor.id B) ⟶ F)

/-- The zigzag at the values of `G` as a module transformation. -/
abbrev zagTransformation (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (ε : G.comp F ⟶ ModuleTwoFunctor.id B) : G ⟶ G :=
  (rightUnitTransformationInv G : G ⟶ G.comp (ModuleTwoFunctor.id A)) ≫ preTransformation G η ≫
    (assocTransformationInv G F G : G.comp (F.comp G) ⟶ (G.comp F).comp G) ≫
    postTransformation ε G ≫ (leftUnitTransformation G : (ModuleTwoFunctor.id B).comp G ⟶ G)

/-- The component of the zigzag at the values of `F`. -/
def zigTransformationApp (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (ε : G.comp F ⟶ ModuleTwoFunctor.id B) (m : M) :
    (zigTransformation η ε).trans.app m ≅ F.map (η.trans.app m) ≫ ε.trans.app (F.obj m) :=
  λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)

/-- The component of the zigzag at the values of `G`. -/
def zagTransformationApp (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (ε : G.comp F ⟶ ModuleTwoFunctor.id B) (n : N) :
    (zagTransformation η ε).trans.app n ≅ η.trans.app (G.obj n) ≫ G.map (ε.trans.app n) :=
  λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)

section Reverse

/-- Left adjoints of the unit and of the counit form a biadjunction in the other order. -/
theorem IsBiadjunction.reverse (h : IsBiadjunction η ε) {η₀ : F.comp G ⟶ ModuleTwoFunctor.id A}
    (adjη : η₀ ⊣ η) {ε₀ : ModuleTwoFunctor.id B ⟶ G.comp F} (adjε : ε₀ ⊣ ε) :
    IsBiadjunction (F := G) (G := F) ε₀ η₀ where
  zig n := IsEquivalence.of_adjunction
    ((G.toPseudofunctor.mapAdjunction (appAdjunction adjε n)).comp (appAdjunction adjη (G.obj n)))
    (h.zag n)
  zag m := IsEquivalence.of_adjunction
    ((appAdjunction adjε (F.obj m)).comp (F.toPseudofunctor.mapAdjunction (appAdjunction adjη m)))
    (h.zig m)

end Reverse

section Regular

variable {F₁ F₂ : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}

/-- Out of the regular module, a transformation that is an equivalence at the unit is one at
every object. -/
theorem isEquivalence_app_of_unit (θ : F₁ ⟶ F₂)
    (h : IsEquivalence (θ.trans.app MC.tensorUnit.unit)) (c : C) :
    IsEquivalence (θ.trans.app c) := by
  have h₁ : IsEquivalence (θ.trans.app (MC.tensorObj c MC.tensorUnit.unit)) :=
    IsEquivalence.of_comp_left (F₁.isEquivalence_χApp c MC.tensorUnit.unit) <|
      IsEquivalence.of_iso (θ.comparison c MC.tensorUnit.unit).symm
        ((isEquivalence_actHom_id (B := B) c h).comp (F₂.isEquivalence_χApp c MC.tensorUnit.unit))
  exact IsEquivalence.of_comp_left (IsEquivalence.map' F₁.toPseudofunctor (isEquivalence_rApp c)) <|
    IsEquivalence.of_iso (θ.trans.naturality (MC.tensorUnit.rApp c)).symm
      (h₁.comp (IsEquivalence.map' F₂.toPseudofunctor (isEquivalence_rApp c)))

end Regular

end HigherFusion.ModuleTwoFunctor

end
