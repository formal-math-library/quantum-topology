/-
Finite tensor categories and bimodule categories with objects and morphisms in one universe.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Copies of tensor categories in one universe

Every category `C` has the copy `AsSmall C`, in which objects and morphisms live in one universe.
It carries all the structure of `C`.

* `FurtherTheory.smallTensorCat C`, `FurtherTheory.smallBimodCat M`: the copies of a finite tensor
  category and of a finite bimodule category.
* `FurtherTheory.smallUp C`, `FurtherTheory.smallBimodUp M`: the equivalences from `C` and `M` to
  their copies; the first is monoidal.
-/

noncomputable section

universe w v u v' u'

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

/-- A right exact linear functor between two linear equivalences is right exact linear. -/
theorem isRightExactLinear_comp {k : Type w} [Field k] {A B : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [Category.{v} B] [Preadditive B] [Linear k B] {A' B' : Type u'}
    [Category.{v'} A'] [Preadditive A'] [Linear k A'] [Category.{v'} B'] [Preadditive B']
    [Linear k B'] (E : A' ⥤ A) {F : A ⥤ B} (h : IsRightExactLinear k F) (E' : B ⥤ B')
    [E.IsEquivalence] [E.Additive] [E.Linear k] [E'.IsEquivalence] [E'.Additive] [E'.Linear k] :
    IsRightExactLinear k (E ⋙ F ⋙ E') :=
  have := h.1
  have := h.2.1
  have := h.2.2
  have : PreservesFiniteColimits E := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits E' := ⟨fun _ _ _ => inferInstance⟩
  have := comp_preservesFiniteColimits F E'
  ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩

namespace SmallCopy

section Category

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

instance : (AsSmall.up.{v, u, 0} (C := C)).IsEquivalence :=
  AsSmall.equiv.isEquivalence_functor

instance : (AsSmall.down.{v, u, 0} (C := C)).IsEquivalence :=
  AsSmall.equiv.isEquivalence_inverse

/-- The linear structure of the copy. -/
@[instance_reducible]
def linear [Preadditive C] [Linear k C] : Linear k (AsSmall.{0} C) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.1⟩⟩
    AsSmall.down.map_injective.module k (AsSmall.down.mapAddHom (X := X) (Y := Y)) fun _ _ => rfl
  smul_comp X Y Z r f g := congrArg ULift.up (Linear.smul_comp X.1 Y.1 Z.1 r f.1 g.1)
  comp_smul X Y Z f r g := congrArg ULift.up (Linear.comp_smul X.1 Y.1 Z.1 f.1 r g.1)

/-- The monoidal structure of the copy. -/
@[instance_reducible]
def monoidal [MonoidalCategory C] : MonoidalCategory (AsSmall.{0} C) where
  tensorObj X Y := ⟨X.1 ⊗ Y.1⟩
  whiskerLeft X _ _ f := ⟨X.1 ◁ f.1⟩
  whiskerRight f Y := ⟨f.1 ▷ Y.1⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := AsSmall.up.mapIso (α_ X.1 Y.1 Z.1)
  leftUnitor X := AsSmall.up.mapIso (λ_ X.1)
  rightUnitor X := AsSmall.up.mapIso (ρ_ X.1)
  tensorHom_def f g := congrArg ULift.up (MonoidalCategory.tensorHom_def f.1 g.1)
  id_tensorHom_id X Y := congrArg ULift.up (MonoidalCategory.id_tensorHom_id X.1 Y.1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    congrArg ULift.up (MonoidalCategory.tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id X Y := congrArg ULift.up (MonoidalCategory.whiskerLeft_id X.1 Y.1)
  id_whiskerRight X Y := congrArg ULift.up (MonoidalCategory.id_whiskerRight X.1 Y.1)
  associator_naturality f g h :=
    congrArg ULift.up (MonoidalCategory.associator_naturality f.1 g.1 h.1)
  leftUnitor_naturality f := congrArg ULift.up (MonoidalCategory.leftUnitor_naturality f.1)
  rightUnitor_naturality f := congrArg ULift.up (MonoidalCategory.rightUnitor_naturality f.1)
  pentagon X Y Z W := congrArg ULift.up (MonoidalCategory.pentagon X.1 Y.1 Z.1 W.1)
  triangle X Y := congrArg ULift.up (MonoidalCategory.triangle X.1 Y.1)

attribute [local instance] linear monoidal

/-- The passage to the copy is monoidal, with identities as structure morphisms. -/
@[instance_reducible]
def upMonoidal [MonoidalCategory C] : (AsSmall.up.{v, u, 0} (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z =>
        (Category.comp_id (AsSmall.up.map (f ▷ Z))).trans
          (Category.id_comp (AsSmall.up.map (f ▷ Z))).symm
      μIso_hom_natural_right := fun X f =>
        (Category.comp_id (AsSmall.up.map (X ◁ f))).trans
          (Category.id_comp (AsSmall.up.map (X ◁ f))).symm
      associativity := fun X Y Z => congrArg ULift.up (by
        change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp)
      left_unitality := fun X => congrArg ULift.up (by
        change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X => congrArg ULift.up (by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

variable [Preadditive C] [Linear k C]

instance : (AsSmall.up.{v, u, 0} (C := C)).Linear k := ⟨fun _ _ => rfl⟩

instance : (AsSmall.down.{v, u, 0} (C := C)).Linear k := ⟨fun _ _ => rfl⟩

/-- The copy of a finite category is finite. -/
theorem isFiniteAbelian (h : IsFiniteAbelian k C) : IsFiniteAbelian k (AsSmall.{0} C) :=
  haveI : (AsSmall.equiv.{v, u, 0} (C := C)).functor.Additive :=
    inferInstanceAs (AsSmall.up.{v, u, 0} (C := C)).Additive
  haveI : (AsSmall.equiv.{v, u, 0} (C := C)).functor.Linear k :=
    inferInstanceAs ((AsSmall.up.{v, u, 0} (C := C)).Linear k)
  IsFiniteAbelian.of_equivalence k AsSmall.equiv.{v, u, 0}

end Category

section Action

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M]

attribute [local instance] monoidal

/-- The left action on the copy. -/
@[instance_reducible]
def leftAction [MonoidalLeftAction C M] : MonoidalLeftAction (AsSmall.{0} C) (AsSmall.{0} M) where
  actionObj c m := ⟨c.1 ⊙ₗ m.1⟩
  actionHomLeft f m := ⟨f.1 ⊵ₗ m.1⟩
  actionHomRight c _ _ g := ⟨c.1 ⊴ₗ g.1⟩
  actionHom f g := ⟨f.1 ⊙ₗₘ g.1⟩
  actionAssocIso c c' m := AsSmall.up.mapIso (αₗ c.1 c'.1 m.1)
  actionUnitIso m := AsSmall.up.mapIso (λₗ m.1)
  actionHom_def f g := congrArg ULift.up (MonoidalLeftAction.actionHom_def f.1 g.1)
  actionHomRight_id c m := congrArg ULift.up (MonoidalLeftAction.actionHomRight_id c.1 m.1)
  id_actionHomLeft c m := congrArg ULift.up (MonoidalLeftAction.id_actionHomLeft c.1 m.1)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    congrArg ULift.up (MonoidalLeftAction.actionHom_comp f₁.1 f₂.1 g₁.1 g₂.1)
  actionAssocIso_hom_naturality f g h :=
    congrArg ULift.up (MonoidalLeftAction.actionAssocIso_hom_naturality f.1 g.1 h.1)
  actionUnitIso_hom_naturality f :=
    congrArg ULift.up (MonoidalLeftAction.actionUnitIso_hom_naturality (C := C) f.1)
  whiskerLeft_actionHomLeft c _ _ f m :=
    congrArg ULift.up (MonoidalLeftAction.whiskerLeft_actionHomLeft c.1 f.1 m.1)
  whiskerRight_actionHomLeft c f m :=
    congrArg ULift.up (MonoidalLeftAction.whiskerRight_actionHomLeft c.1 f.1 m.1)
  associator_actionHom c₁ c₂ c₃ m :=
    congrArg ULift.up (MonoidalLeftAction.associator_actionHom c₁.1 c₂.1 c₃.1 m.1)
  leftUnitor_actionHom c m := congrArg ULift.up (MonoidalLeftAction.leftUnitor_actionHom c.1 m.1)
  rightUnitor_actionHom c m := congrArg ULift.up (MonoidalLeftAction.rightUnitor_actionHom c.1 m.1)

/-- The right action on the copy. -/
@[instance_reducible]
def rightAction [MonoidalRightAction D M] :
    MonoidalRightAction (AsSmall.{0} D) (AsSmall.{0} M) where
  actionObj m d := ⟨m.1 ⊙ᵣ d.1⟩
  actionHomLeft g d := ⟨g.1 ⊵ᵣ d.1⟩
  actionHomRight m _ _ f := ⟨m.1 ⊴ᵣ f.1⟩
  actionHom g f := ⟨g.1 ⊙ᵣₘ f.1⟩
  actionAssocIso m d d' := AsSmall.up.mapIso (αᵣ m.1 d.1 d'.1)
  actionUnitIso m := AsSmall.up.mapIso (ρᵣ m.1)
  actionHom_def g f := congrArg ULift.up (MonoidalRightAction.actionHom_def g.1 f.1)
  actionHomRight_id d m := congrArg ULift.up (MonoidalRightAction.actionHomRight_id d.1 m.1)
  id_actionHomLeft d m := congrArg ULift.up (MonoidalRightAction.id_actionHomLeft d.1 m.1)
  actionHom_comp g₁ g₂ f₁ f₂ :=
    congrArg ULift.up (MonoidalRightAction.actionHom_comp g₁.1 g₂.1 f₁.1 f₂.1)
  actionAssocIso_hom_naturality f g h :=
    congrArg ULift.up (MonoidalRightAction.actionAssocIso_hom_naturality f.1 g.1 h.1)
  actionUnitIso_hom_naturality f :=
    congrArg ULift.up (MonoidalRightAction.actionUnitIso_hom_naturality (C := D) f.1)
  actionHomRight_whiskerRight f d m :=
    congrArg ULift.up (MonoidalRightAction.actionHomRight_whiskerRight f.1 d.1 m.1)
  whiskerRight_actionHomLeft d _ _ f m :=
    congrArg ULift.up (MonoidalRightAction.whiskerRight_actionHomLeft d.1 f.1 m.1)
  actionHom_associator c₁ c₂ c₃ m :=
    congrArg ULift.up (MonoidalRightAction.actionHom_associator c₁.1 c₂.1 c₃.1 m.1)
  actionHom_leftUnitor d m := congrArg ULift.up (MonoidalRightAction.actionHom_leftUnitor d.1 m.1)
  actionHom_rightUnitor d m := congrArg ULift.up (MonoidalRightAction.actionHom_rightUnitor d.1 m.1)

attribute [local instance] leftAction rightAction

/-- The middle associators of the copy. -/
@[instance_reducible]
def bimodule [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] :
    BimoduleCategory (AsSmall.{0} C) (AsSmall.{0} D) (AsSmall.{0} M) where
  middleAssocIso c m d := AsSmall.up.mapIso (BimoduleCategory.middleAssocIso c.1 m.1 d.1)
  middleAssocIso_hom_naturality f g h :=
    congrArg ULift.up (BimoduleCategory.middleAssocIso_hom_naturality f.1 g.1 h.1)
  pentagon_left c c' m d := congrArg ULift.up (BimoduleCategory.pentagon_left c.1 c'.1 m.1 d.1)
  pentagon_right c m d d' := congrArg ULift.up (BimoduleCategory.pentagon_right c.1 m.1 d.1 d'.1)
  triangle_left m d := congrArg ULift.up (BimoduleCategory.triangle_left (C := C) m.1 d.1)
  triangle_right c m := congrArg ULift.up (BimoduleCategory.triangle_right (D := D) c.1 m.1)

end Action

end SmallCopy

attribute [local instance] SmallCopy.linear SmallCopy.monoidal SmallCopy.upMonoidal

variable {k : Type w} [Field k]

/-- The copy of a finite tensor category in one universe. -/
def smallTensorCat (C : FinTensorCat.{w, v, u} k) : FinTensorCat.{w, max v u, max v u} k where
  carrier := AsSmall.{0} C.carrier
  isFiniteAbelian := SmallCopy.isFiniteAbelian C.isFiniteAbelian
  tensor_bilinear :=
    ⟨fun X => isRightExactLinear_comp AsSmall.down (C.tensor_bilinear.1 (ULift.down X)) AsSmall.up,
      fun Y => isRightExactLinear_comp AsSmall.down (C.tensor_bilinear.2 (ULift.down Y)) AsSmall.up⟩
  rigid :=
    C.rigid.elim fun _ =>
      let _ : (AsSmall.equiv.{v, u, 0} (C := C.carrier)).functor.Monoidal :=
        inferInstanceAs (AsSmall.up.{v, u, 0} (C := C.carrier)).Monoidal
      let _ := (AsSmall.equiv.{v, u, 0} (C := C.carrier)).inverseMonoidal
      ⟨rigidCategoryOfEquivalence (AsSmall.equiv.{v, u, 0} (C := C.carrier)).symm.toAdjunction⟩

/-- The equivalence from a finite tensor category to its copy. -/
def smallUp (C : FinTensorCat.{w, v, u} k) : C.carrier ⥤ (smallTensorCat C).carrier :=
  AsSmall.up

section

variable (C : FinTensorCat.{w, v, u} k)

instance : (smallUp C).IsEquivalence :=
  inferInstanceAs (AsSmall.up.{v, u, 0} (C := C.carrier)).IsEquivalence

instance : (smallUp C).Additive :=
  inferInstanceAs (AsSmall.up.{v, u, 0} (C := C.carrier)).Additive

instance : (smallUp C).Linear k :=
  inferInstanceAs ((AsSmall.up.{v, u, 0} (C := C.carrier)).Linear k)

instance : (smallUp C).Monoidal :=
  inferInstanceAs (AsSmall.up.{v, u, 0} (C := C.carrier)).Monoidal

end

/-- The copy of a finite bimodule category in one universe. -/
def smallBimodCat {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    FinBimodCat k (smallTensorCat C) (smallTensorCat D) where
  carrier := AsSmall.{0} M.carrier
  leftAction := SmallCopy.leftAction
  rightAction := SmallCopy.rightAction
  bimodule := SmallCopy.bimodule
  isFiniteAbelian := SmallCopy.isFiniteAbelian M.isFiniteAbelian
  leftAction_bilinear :=
    ⟨fun X => isRightExactLinear_comp AsSmall.down (M.leftAction_bilinear.1 (ULift.down X))
        AsSmall.up,
      fun Y => isRightExactLinear_comp AsSmall.down (M.leftAction_bilinear.2 (ULift.down Y))
        AsSmall.up⟩
  rightAction_bilinear :=
    ⟨fun X => isRightExactLinear_comp AsSmall.down (M.rightAction_bilinear.1 (ULift.down X))
        AsSmall.up,
      fun Y => isRightExactLinear_comp AsSmall.down (M.rightAction_bilinear.2 (ULift.down Y))
        AsSmall.up⟩

/-- The equivalence from a finite bimodule category to its copy. -/
def smallBimodUp {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    M.carrier ⥤ (smallBimodCat M).carrier :=
  AsSmall.up

instance {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    (smallBimodUp M).IsEquivalence :=
  inferInstanceAs (AsSmall.up.{v, u, 0} (C := M.carrier)).IsEquivalence

end FurtherTheory
