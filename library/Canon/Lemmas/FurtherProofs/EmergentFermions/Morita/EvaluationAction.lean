/-
The action of the endofunctors of a module 2-category by evaluation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence

/-!
# Evaluation of endofunctors as an action

The linear endofunctors of a module 2-category `M` act on `M`: the value of the action at `(F, m)`
is `F m`, and at `(θ, x)` it is `F x` followed by the component of `θ`.

* `FurtherProofs.EmergentFermions.evalAct`: the action as a pseudofunctor of two variables.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The comparison of the value of the action at composites with the composite of the values. -/
def evalComp {X Y Z : LinearModuleEnd k A × M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    X.1.1.map (f.2 ≫ g.2) ≫ (f.1 ≫ g.1).hom.trans.app Z.2 ≅
      (X.1.1.map f.2 ≫ f.1.hom.trans.app Y.2) ≫ Y.1.1.map g.2 ≫ g.1.hom.trans.app Z.2 :=
  whiskerRightIso (X.1.1.mapComp f.2 g.2) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (f.1.hom.trans.naturality g.2) _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm

/-- The endofunctors of a module 2-category act on it by evaluation. -/
def evalAct : LinearModuleEnd k A × M ⥤ᵖ M where
  obj X := X.1.1.obj X.2
  map {X Y} f := X.1.1.map f.2 ≫ f.1.hom.trans.app Y.2
  map₂ {X Y f g} η := X.1.1.map₂ η.2 ▷ f.1.hom.trans.app Y.2 ≫
    X.1.1.map g.2 ◁ cellApp k A η.1 Y.2
  map₂_id {X Y} f := by
    change X.1.1.map₂ (𝟙 f.2) ▷ _ ≫ _ ◁ 𝟙 _ = _
    simp
  map₂_comp {X Y f g h} η θ := by
    change X.1.1.map₂ (η.2 ≫ θ.2) ▷ _ ≫ _ ◁ (cellApp k A η.1 Y.2 ≫ cellApp k A θ.1 Y.2) = _
    simp [whisker_exchange_assoc]
  mapId X := ρ_ _ ≪≫ X.1.1.mapId X.2
  mapComp f g := evalComp k A f g
  map₂_whisker_left {X Y Z} f g h η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact comp_whiskerLeft_component f.1.hom.trans f.2 η.2 (cellApp k A η.1 Z.2)
  map₂_whisker_right {X Y Z f g} η h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact comp_whiskerRight_component f.1.hom.trans g.1.hom.trans η.2 h.2 η.1.hom.1
  map₂_associator {X Y Z W} f g h := by
    have e : (X.1.1.map₂ (α_ f.2 g.2 h.2).hom ▷ _ ≫ _ ◁ _) ≫ (evalComp k A f (g ≫ h)).hom ≫
        _ ◁ (evalComp k A g h).hom =
      (evalComp k A (f ≫ g) h).hom ≫ (evalComp k A f g).hom ▷ _ ≫ (α_ _ _ _).hom :=
      comp_associator_component f.1.hom.trans g.1.hom.trans (h.1.hom.trans.app W.2) f.2 g.2 h.2
    simp only [← Category.assoc] at e ⊢
    rw [Iso.eq_comp_inv, ← cancel_mono (_ ◁ (evalComp k A g h).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at e ⊢
    exact e
  map₂_left_unitor {X Y} f := comp_leftUnitor_component f.2 (f.1.hom.trans.app Y.2)
  map₂_right_unitor {X Y} f := comp_rightUnitor_component f.1.hom.trans f.2

end FurtherProofs.EmergentFermions

end
