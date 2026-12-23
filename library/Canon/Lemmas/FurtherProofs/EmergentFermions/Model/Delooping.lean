import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Deloopings over a monoid

Let the objects of a braided category `M` be steps between the elements of a monoid `K`, so that
tensor products are composites of steps and also products of steps. Then the elements of `K` are the
objects of a bicategory whose 1-morphisms are the steps and whose 2-morphisms are those of `M`. It
has a tensor product, the braiding being the interchange.

## Main definitions

* `FurtherProofs.EmergentFermions.StepRelation`: steps between the elements of a monoid.
* `FurtherProofs.EmergentFermions.StepDelooping`: the bicategory.
* `FurtherProofs.EmergentFermions.StepDelooping.tensor`: its tensor product.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- Objects of a monoidal category as steps between the elements of a monoid. -/
structure StepRelation (M : Type u) [Category.{v} M] [MonoidalCategory M] (K : Type w) [Monoid K]
    where
  /-- The object is a step from the first element to the second. -/
  IsStep : K → K → M → Prop
  unit (k : K) : IsStep k k (𝟙_ M)
  comp {k l m : K} {X Y : M} : IsStep k l X → IsStep l m Y → IsStep k m (X ⊗ Y)
  tensor {k k' l l' : K} {X Y : M} : IsStep k k' X → IsStep l l' Y →
    IsStep (k * l) (k' * l') (X ⊗ Y)

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {K : Type w} [Monoid K]

/-- The elements of the monoid as objects of a bicategory. -/
structure StepDelooping (R : StepRelation M K) where
  /-- The element. -/
  elt : K

namespace StepDelooping

variable {R : StepRelation M K}

/-- A 1-morphism is a step. -/
structure Hom (x y : StepDelooping R) where
  /-- The object of the category. -/
  obj : M
  isStep : R.IsStep x.elt y.elt obj

instance (x y : StepDelooping R) : Category (Hom x y) where
  Hom f g := f.obj ⟶ g.obj
  id f := 𝟙 f.obj
  comp p q := p ≫ q

/-- An isomorphism of objects as one of 1-morphisms. -/
def homIso {x y : StepDelooping R} {f g : Hom x y} (e : f.obj ≅ g.obj) : f ≅ g :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

instance : Bicategory (StepDelooping R) where
  Hom := Hom
  id x := ⟨𝟙_ M, R.unit x.elt⟩
  comp f g := ⟨f.obj ⊗ g.obj, R.comp f.isStep g.isStep⟩
  whiskerLeft f _ _ η := MonoidalCategory.whiskerLeft (C := M) f.obj η
  whiskerRight η h := MonoidalCategory.whiskerRight (C := M) η h.obj
  associator f g h := homIso (α_ f.obj g.obj h.obj)
  leftUnitor f := homIso (λ_ f.obj)
  rightUnitor f := homIso (ρ_ f.obj)
  whiskerLeft_id _ _ := MonoidalCategory.whiskerLeft_id (C := M) _ _
  whiskerLeft_comp _ _ _ _ _ _ := MonoidalCategory.whiskerLeft_comp (C := M) _ _ _
  id_whiskerLeft η := MonoidalCategory.id_whiskerLeft (C := M) η
  comp_whiskerLeft _ _ _ _ η := MonoidalCategory.tensor_whiskerLeft (C := M) _ _ η
  id_whiskerRight _ _ := MonoidalCategory.id_whiskerRight (C := M) _ _
  comp_whiskerRight η θ i := MonoidalCategory.comp_whiskerRight (C := M) η θ i.obj
  whiskerRight_id η := MonoidalCategory.whiskerRight_id (C := M) η
  whiskerRight_comp η _ _ := MonoidalCategory.whiskerRight_tensor (C := M) η _ _
  whisker_assoc _ _ _ η _ := MonoidalCategory.whisker_assoc (C := M) _ η _
  whisker_exchange η θ := MonoidalCategory.whisker_exchange (C := M) η θ
  pentagon _ _ _ _ := MonoidalCategory.pentagon (C := M) _ _ _ _
  triangle _ _ := MonoidalCategory.triangle (C := M) _ _

section Linear

variable [Preadditive M]

instance (x y : StepDelooping R) : Preadditive (x ⟶ y) where
  homGroup f g := inferInstanceAs (AddCommGroup (Hom.obj f ⟶ Hom.obj g))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := M) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := M) _ _ _ f g g'

instance (k : Type*) [Field k] [Linear k M] (x y : StepDelooping R) : Linear k (x ⟶ y) where
  homModule f g := inferInstanceAs (Module k (Hom.obj f ⟶ Hom.obj g))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := M) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := M) _ _ _ f r g

end Linear

section Tensor

variable [BraidedCategory M]

variable (R) in
/-- The tensor product: the product of the monoid on objects and the tensor product of the category
on 1-morphisms and 2-morphisms. The interchange is the braiding. -/
def tensor : Pseudofunctor (StepDelooping R × StepDelooping R) (StepDelooping R) where
  obj x := ⟨x.1.elt * x.2.elt⟩
  map f := (⟨Hom.obj f.1 ⊗ Hom.obj f.2, R.tensor (Hom.isStep f.1) (Hom.isStep f.2)⟩ : Hom _ _)
  map₂ η := MonoidalCategory.tensorHom (C := M) η.1 η.2
  map₂_id _ := MonoidalCategory.id_tensorHom_id (C := M) _ _
  map₂_comp _ _ := (MonoidalCategory.tensorHom_comp_tensorHom (C := M) _ _ _ _).symm
  mapId _ := homIso (λ_ (𝟙_ M))
  mapComp f g := homIso
    { hom := tensorμ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2) (Hom.obj g.2)
      inv := tensorδ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2) (Hom.obj g.2)
      hom_inv_id := tensorμ_tensorδ _ _ _ _
      inv_hom_id := tensorδ_tensorμ _ _ _ _ }
  map₂_whisker_left f g h η := by
    change ((Hom.obj f.1 ◁ (η.1 : Hom.obj g.1 ⟶ Hom.obj h.1)) ⊗ₘ
        (Hom.obj f.2 ◁ (η.2 : Hom.obj g.2 ⟶ Hom.obj h.2))) =
      tensorμ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2) (Hom.obj g.2) ≫
        (Hom.obj f.1 ⊗ Hom.obj f.2) ◁
          ((η.1 : Hom.obj g.1 ⟶ Hom.obj h.1) ⊗ₘ (η.2 : Hom.obj g.2 ⟶ Hom.obj h.2)) ≫
          tensorδ (Hom.obj f.1) (Hom.obj h.1) (Hom.obj f.2) (Hom.obj h.2)
    have e := tensorμ_natural (𝟙 (Hom.obj f.1)) (η.1 : Hom.obj g.1 ⟶ _) (𝟙 (Hom.obj f.2))
      (η.2 : Hom.obj g.2 ⟶ _)
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id] at e
    rw [← reassoc_of% e, tensorμ_tensorδ, Category.comp_id]
  map₂_whisker_right {_ _ _ f g} η h := by
    change MonoidalCategory.tensorHom (C := M)
        (MonoidalCategory.whiskerRight (C := M) η.1 (Hom.obj h.1))
        (MonoidalCategory.whiskerRight (C := M) η.2 (Hom.obj h.2)) =
      tensorμ (Hom.obj f.1) (Hom.obj h.1) (Hom.obj f.2) (Hom.obj h.2) ≫
        MonoidalCategory.whiskerRight (C := M) (MonoidalCategory.tensorHom (C := M) η.1 η.2)
          (Hom.obj h.1 ⊗ Hom.obj h.2) ≫
          tensorδ (Hom.obj g.1) (Hom.obj h.1) (Hom.obj g.2) (Hom.obj h.2)
    have e := tensorμ_natural (C := M) η.1 (𝟙 (Hom.obj h.1)) η.2 (𝟙 (Hom.obj h.2))
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight] at e
    rw [← reassoc_of% e, tensorμ_tensorδ, Category.comp_id]
  map₂_associator f g h := by
    change ((α_ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj h.1)).hom ⊗ₘ
        (α_ (Hom.obj f.2) (Hom.obj g.2) (Hom.obj h.2)).hom) =
      tensorμ (Hom.obj f.1 ⊗ Hom.obj g.1) (Hom.obj h.1) (Hom.obj f.2 ⊗ Hom.obj g.2)
          (Hom.obj h.2) ≫
        tensorμ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2) (Hom.obj g.2) ▷
            (Hom.obj h.1 ⊗ Hom.obj h.2) ≫
          (α_ (Hom.obj f.1 ⊗ Hom.obj f.2) (Hom.obj g.1 ⊗ Hom.obj g.2)
            (Hom.obj h.1 ⊗ Hom.obj h.2)).hom ≫
            (Hom.obj f.1 ⊗ Hom.obj f.2) ◁
                tensorδ (Hom.obj g.1) (Hom.obj h.1) (Hom.obj g.2) (Hom.obj h.2) ≫
              tensorδ (Hom.obj f.1) (Hom.obj g.1 ⊗ Hom.obj h.1) (Hom.obj f.2)
                (Hom.obj g.2 ⊗ Hom.obj h.2)
    rw [reassoc_of% (associator_monoidal (Hom.obj f.1) (Hom.obj g.1) (Hom.obj h.1) (Hom.obj f.2)
        (Hom.obj g.2) (Hom.obj h.2)), ← MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_tensorδ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, tensorμ_tensorδ, Category.comp_id]
  map₂_left_unitor f := leftUnitor_monoidal (Hom.obj f.1) (Hom.obj f.2)
  map₂_right_unitor f := rightUnitor_monoidal (Hom.obj f.1) (Hom.obj f.2)

end Tensor

end StepDelooping

end FurtherProofs.EmergentFermions
