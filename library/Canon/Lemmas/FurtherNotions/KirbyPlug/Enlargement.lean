/-
Ribbon categories with rings and additional morphisms between the same objects.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Rings

/-!
# Enlargements of a ribbon category with rings

An enlargement of a ribbon category with rings (`FurtherNotions.KirbyPlug.Rings`) has the same objects
and the same tensor products of objects, and more morphisms, which can be added.  The associators,
the unitors, the braiding, the duals, the twist and the rings are those of the given category.  So
an enlargement of an enlargement is an enlargement of the first category, and morphisms of different
enlargements can be compared without renaming objects.

## Main definitions

* `FurtherNotions.KirbyPlug.Enlargement R`: enlargements.
* `FurtherNotions.KirbyPlug.Enlargement.Obj`: the preadditive ribbon category.
* `FurtherNotions.KirbyPlug.Enlargement.rings`: its rings.
* `FurtherNotions.KirbyPlug.Enlargement.Map`: functors between enlargements which fix all objects and
  the morphisms of the given category.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- An **enlargement** of a ribbon category with rings: more morphisms between the same objects, for
which the structure morphisms, the braiding, the twist and the rings are still natural. -/
structure Enlargement (R : Rings θ) where
  /-- The morphisms. -/
  Hom : C → C → Type w
  [addCommGroup (X Y : C) : AddCommGroup (Hom X Y)]
  /-- The morphisms of the given category. -/
  of {X Y : C} (f : X ⟶ Y) : Hom X Y
  /-- The composition of morphisms. -/
  comp {X Y Z : C} : Hom X Y →+ Hom Y Z →+ Hom X Z
  /-- The tensor product of morphisms. -/
  tensor {X Y X' Y' : C} : Hom X Y →+ Hom X' Y' →+ Hom (X ⊗ X') (Y ⊗ Y')
  of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : of (f ≫ g) = comp (of f) (of g)
  of_tensor {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : of (f ⊗ₘ g) = tensor (of f) (of g)
  id_comp {X Y : C} (f : Hom X Y) : comp (of (𝟙 X)) f = f
  comp_id {X Y : C} (f : Hom X Y) : comp f (of (𝟙 Y)) = f
  assoc {W X Y Z : C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h)
  tensor_comp {X Y Z X' Y' Z' : C} (f : Hom X Y) (f' : Hom X' Y') (g : Hom Y Z) (g' : Hom Y' Z') :
    comp (tensor f f') (tensor g g') = tensor (comp f g) (comp f' g')
  associator {X Y X' Y' X'' Y'' : C} (f : Hom X Y) (g : Hom X' Y') (h : Hom X'' Y'') :
    comp (tensor (tensor f g) h) (of (α_ Y Y' Y'').hom) =
      comp (of (α_ X X' X'').hom) (tensor f (tensor g h))
  leftUnitor {X Y : C} (f : Hom X Y) :
    comp (tensor (of (𝟙 (𝟙_ C))) f) (of (λ_ Y).hom) = comp (of (λ_ X).hom) f
  rightUnitor {X Y : C} (f : Hom X Y) :
    comp (tensor f (of (𝟙 (𝟙_ C)))) (of (ρ_ Y).hom) = comp (of (ρ_ X).hom) f
  braiding {X Y X' Y' : C} (f : Hom X Y) (g : Hom X' Y') :
    comp (tensor f g) (of (β_ Y Y').hom) = comp (of (β_ X X').hom) (tensor g f)
  twist {X Y : C} (f : Hom X Y) : comp f (of (θ.hom.app Y)) = comp (of (θ.hom.app X)) f
  ring {X Y : C} (f : Hom X Y) : comp f (of (R.ring Y)) = comp (of (R.ring X)) f

namespace Enlargement

variable {R : Rings θ}

instance (E : Enlargement R) (X Y : C) : AddCommGroup (E.Hom X Y) :=
  E.addCommGroup X Y

/-- The objects of an enlargement. -/
@[ext]
structure Obj (E : Enlargement R) where
  /-- The object of the given category. -/
  base : C

variable {E : Enlargement R} {W X Y Z : E.Obj}

instance category : Category E.Obj where
  Hom X Y := E.Hom X.base Y.base
  id X := E.of (𝟙 X.base)
  comp f g := E.comp f g
  id_comp := E.id_comp
  comp_id := E.comp_id
  assoc := E.assoc

instance preadditive : Preadditive E.Obj where
  homGroup X Y := E.addCommGroup X.base Y.base
  add_comp X Y Z f f' g := by
    exact AddMonoidHom.map_mul₂ (E.comp (X := X.base) (Y := Y.base) (Z := Z.base)) f f' g
  comp_add X Y Z f g g' := by
    exact (E.comp (X := X.base) (Y := Y.base) (Z := Z.base) f).map_add g g'

/-- A morphism of the given category. -/
def incl (f : X.base ⟶ Y.base) : X ⟶ Y :=
  E.of f

/-- The inclusion of the given category respects composition. -/
@[simp] theorem incl_comp (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (incl f : X ⟶ Y) ≫ (incl g : Y ⟶ Z) = incl (f ≫ g) :=
  (E.of_comp f g).symm

/-- The inclusion of the given category respects identities. -/
@[simp] theorem incl_id (X : E.Obj) : (incl (𝟙 X.base) : X ⟶ X) = 𝟙 X :=
  rfl

/-- An isomorphism of the given category. -/
def inclIso (e : X.base ≅ Y.base) : X ≅ Y where
  hom := incl e.hom
  inv := incl e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

instance monoidalCategoryStruct : MonoidalCategoryStruct E.Obj where
  tensorObj X Y := ⟨X.base ⊗ Y.base⟩
  tensorHom f g := E.tensor f g
  whiskerLeft X _ _ f := E.tensor (E.of (𝟙 X.base)) f
  whiskerRight f X := E.tensor f (E.of (𝟙 X.base))
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := inclIso (α_ X.base Y.base Z.base)
  leftUnitor X := inclIso (λ_ X.base)
  rightUnitor X := inclIso (ρ_ X.base)

/-- The inclusion of the given category respects tensor products of morphisms. -/
theorem incl_tensorHom {X' Y' : E.Obj} (f : X.base ⟶ Y.base) (g : X'.base ⟶ Y'.base) :
    (incl f : X ⟶ Y) ⊗ₘ (incl g : X' ⟶ Y') = incl (f ⊗ₘ g) :=
  (E.of_tensor f g).symm

instance monoidalCategory : MonoidalCategory E.Obj :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y => by
      rw [← incl_id, ← incl_id, incl_tensorHom, id_tensorHom_id]
      rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => E.tensor_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => E.associator f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => E.leftUnitor f)
    (rightUnitor_naturality := fun f => E.rightUnitor f)
    (pentagon := fun W X Y Z => by
      have h := congrArg E.of (pentagon W.base X.base Y.base Z.base)
      rw [← tensorHom_id, ← id_tensorHom] at h
      simp only [E.of_comp, E.of_tensor] at h
      exact h)
    (triangle := fun X Y => by
      have h := congrArg E.of (triangle X.base Y.base)
      rw [← tensorHom_id, ← id_tensorHom] at h
      simp only [E.of_comp, E.of_tensor] at h
      exact h)

/-- The associator is that of the given category. -/
theorem associator_hom (X Y Z : E.Obj) : (α_ X Y Z).hom = incl (α_ X.base Y.base Z.base).hom :=
  rfl

/-- The inverse of the associator is that of the given category. -/
theorem associator_inv (X Y Z : E.Obj) : (α_ X Y Z).inv = incl (α_ X.base Y.base Z.base).inv :=
  rfl

/-- The inclusion of the given category respects strands on the left. -/
@[simp] theorem whiskerLeft_incl (X : E.Obj) (f : Y.base ⟶ Z.base) :
    X ◁ (incl f : Y ⟶ Z) = incl (X.base ◁ f) := by
  rw [← id_tensorHom, ← id_tensorHom, ← incl_id, incl_tensorHom]

/-- The inclusion of the given category respects strands on the right. -/
@[simp] theorem incl_whiskerRight (f : Y.base ⟶ Z.base) (X : E.Obj) :
    (incl f : Y ⟶ Z) ▷ X = incl (f ▷ X.base) := by
  rw [← tensorHom_id, ← tensorHom_id, ← incl_id, incl_tensorHom]

instance monoidalPreadditive : MonoidalPreadditive E.Obj where
  whiskerLeft_zero {X _ _} := map_zero (E.tensor (E.of (𝟙 X.base)))
  zero_whiskerRight {X _ _} := AddMonoidHom.map_one₂ E.tensor (E.of (𝟙 X.base))
  whiskerLeft_add {X _ _} f g := map_add (E.tensor (E.of (𝟙 X.base))) f g
  add_whiskerRight {X _ _} f g := AddMonoidHom.map_mul₂ E.tensor f g (E.of (𝟙 X.base))

instance braidedCategory : BraidedCategory E.Obj where
  braiding X Y := inclIso (β_ X.base Y.base)
  braiding_naturality_right X _ _ f := E.braiding (E.of (𝟙 X.base)) f
  braiding_naturality_left f Z := E.braiding f (E.of (𝟙 Z.base))
  hexagon_forward X Y Z := by
    simp only [inclIso, associator_hom, incl_comp, incl_whiskerRight, whiskerLeft_incl]
    exact congrArg incl (BraidedCategory.hexagon_forward X.base Y.base Z.base)
  hexagon_reverse X Y Z := by
    simp only [inclIso, associator_inv, incl_comp, incl_whiskerRight, whiskerLeft_incl]
    exact congrArg incl (BraidedCategory.hexagon_reverse X.base Y.base Z.base)

/-- The braiding is that of the given category. -/
theorem braiding_hom (X Y : E.Obj) : (β_ X Y).hom = incl (β_ X.base Y.base).hom :=
  rfl

instance hasRightDual (X : E.Obj) : HasRightDual X where
  rightDual := ⟨X.baseᘁ⟩
  exact :=
    { coevaluation' := incl (η_ X.base X.baseᘁ)
      evaluation' := incl (ε_ X.base X.baseᘁ)
      coevaluation_evaluation' := by
        simp only [associator_inv, incl_comp, incl_whiskerRight, whiskerLeft_incl]
        exact (congrArg incl (ExactPairing.coevaluation_evaluation X.base X.baseᘁ)).trans
          (incl_comp _ _).symm
      evaluation_coevaluation' := by
        simp only [associator_hom, incl_comp, incl_whiskerRight, whiskerLeft_incl]
        exact (congrArg incl (ExactPairing.evaluation_coevaluation X.base X.baseᘁ)).trans
          (incl_comp _ _).symm }

instance rightRigidCategory : RightRigidCategory E.Obj where

/-- The mate of a morphism of the given category is its mate there. -/
theorem rightAdjointMate_incl (f : X.base ⟶ Y.base) :
    rightAdjointMate (incl f : X ⟶ Y) = incl (rightAdjointMate f) := by
  change incl (ρ_ _).inv ≫ _ ◁ incl (η_ X.base X.baseᘁ) ≫ _ ◁ (incl f : X ⟶ Y) ▷ _ ≫
    (α_ _ _ _).inv ≫ incl (ε_ Y.base Y.baseᘁ) ▷ _ ≫ incl (λ_ _).hom = _
  simp [rightAdjointMate, associator_inv]

variable (E) in
/-- The twist of an enlargement. -/
def twistIso : 𝟭 E.Obj ≅ 𝟭 E.Obj :=
  NatIso.ofComponents (fun X => inclIso (θ.app X.base)) fun f => E.twist f

variable (E) in
/-- An enlargement of a ribbon category is a ribbon category with the same twist. -/
theorem isRibbon_twistIso (hθ : TensorCat.IsRibbon θ) : TensorCat.IsRibbon E.twistIso := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · change incl (θ.hom.app (X.base ⊗ Y.base)) = incl (β_ X.base Y.base).hom ≫
      incl (β_ Y.base X.base).hom ≫ (incl (θ.hom.app X.base) ⊗ₘ incl (θ.hom.app Y.base))
    rw [incl_tensorHom]
    erw [incl_comp, incl_comp]
    exact congrArg incl (hθ.1 X.base Y.base)
  · exact (rightAdjointMate_incl _).trans (congrArg incl (hθ.2 X.base))

variable (E) in
/-- The rings of an enlargement. -/
def rings : Rings E.twistIso where
  ring X := incl (R.ring X.base)
  naturality := E.ring
  coevaluation X := by
    change incl (η_ X.base X.baseᘁ) ≫ (incl (R.ring X.base) : X ⟶ X) ▷ Xᘁ =
      incl (η_ X.base X.baseᘁ) ≫ X ◁ (incl (R.ring X.baseᘁ) : Xᘁ ⟶ Xᘁ)
    rw [incl_whiskerRight, whiskerLeft_incl]
    exact (incl_comp _ _).trans ((congrArg incl (R.coevaluation X.base)).trans
      (incl_comp _ _).symm)
  isTransparent X Z := by
    rw [incl_whiskerRight, braiding_hom, braiding_hom, incl_comp, incl_comp]
    exact congrArg incl (R.isTransparent X.base Z.base)
  comp_twist X := (incl_comp _ _).trans (congrArg incl (R.comp_twist X.base))
  comp_ring X Y := by
    rw [whiskerLeft_incl, incl_tensorHom]
    exact (incl_comp _ _).trans (congrArg incl (R.comp_ring X.base Y.base))

/-- A functor between enlargements which is the identity on objects and on the morphisms of the
given category. -/
structure Map (E : Enlargement.{w} R) (E' : Enlargement.{w'} R) where
  /-- The images of the morphisms. -/
  map {X Y : C} : E.Hom X Y →+ E'.Hom X Y
  map_of {X Y : C} (f : X ⟶ Y) : map (E.of f) = E'.of f
  map_comp {X Y Z : C} (f : E.Hom X Y) (g : E.Hom Y Z) :
    map (E.comp f g) = E'.comp (map f) (map g)
  map_tensor {X Y X' Y' : C} (f : E.Hom X Y) (g : E.Hom X' Y') :
    map (E.tensor f g) = E'.tensor (map f) (map g)

namespace Map

variable {E : Enlargement.{w} R} {E' : Enlargement.{w'} R} (F : Map E E') {W X Y Z : E.Obj}

/-- The functor between the categories of two enlargements. -/
def functor : E.Obj ⥤ E'.Obj where
  obj X := ⟨X.base⟩
  map f := F.map f
  map_id _ := F.map_of _
  map_comp := F.map_comp

instance : F.functor.Additive where
  map_add := map_add F.map _ _

/-- A functor of enlargements fixes the morphisms of the given category. -/
@[simp] theorem functor_map_incl (f : X.base ⟶ Y.base) :
    F.functor.map (incl f : X ⟶ Y) = (incl f : (⟨X.base⟩ : E'.Obj) ⟶ ⟨Y.base⟩) :=
  F.map_of f

/-- A functor of enlargements respects tensor products of morphisms. -/
theorem functor_map_tensorHom (f : W ⟶ X) (g : Y ⟶ Z) :
    F.functor.map (f ⊗ₘ g) = F.functor.map f ⊗ₘ F.functor.map g :=
  F.map_tensor f g

/-- A functor of enlargements respects strands on the left. -/
theorem functor_map_whiskerLeft (W : E.Obj) (f : X ⟶ Y) :
    F.functor.map (W ◁ f) = F.functor.obj W ◁ F.functor.map f := by
  rw [← id_tensorHom, ← id_tensorHom, ← F.functor.map_id, functor_map_tensorHom]

/-- A functor of enlargements respects strands on the right. -/
theorem functor_map_whiskerRight (f : X ⟶ Y) (W : E.Obj) :
    F.functor.map (f ▷ W) = F.functor.map f ▷ F.functor.obj W := by
  rw [← tensorHom_id, ← tensorHom_id, ← F.functor.map_id, functor_map_tensorHom]

end Map

end Enlargement

end FurtherNotions.KirbyPlug

end
