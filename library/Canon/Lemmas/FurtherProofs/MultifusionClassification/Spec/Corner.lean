/-
The projection of a braided category to the component of a summand of its unit.
-/
import Canon.TensorCat.ComponentCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Components of braided categories

The component of a summand `U` of the unit of a monoidal category consists of the objects on which
the idempotent of `U` acts as the identity from both sides. In a braided category the component is
braided, and the tensor product with `U` is a braided functor to it.

* `FurtherProofs.MultifusionClassification.Corner`: the component.
* `FurtherProofs.MultifusionClassification.toCorner`: the projection to the component.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherProofs.MultifusionClassification

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The component of a summand of the unit. -/
abbrev Corner := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory

/-- The map from the part of an object in the component. -/
def cornerι (X : C) : U ⊗ X ⟶ X := R.i ▷ X ≫ (λ_ X).hom

instance (X : C) : Mono (cornerι R X) :=
  (SplitMono.mk _ (componentSubcategory_leftUnitor_hom_inv R X)).mono

theorem cornerι_naturality {X Y : C} (f : X ⟶ Y) : U ◁ f ≫ cornerι R Y = cornerι R X ≫ f := by
  rw [cornerι, cornerι, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

variable [BraidedCategory C]

/-- The component of a summand of the unit of a braided category is braided. -/
instance : BraidedCategory (Corner R) where
  braiding X Y := ObjectProperty.isoMk _ (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

/-- The tensor product with the summand is in the component. -/
theorem componentSubcategory_tensorLeft (X : C) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (U ⊗ X) := by
  have h : (R.r ≫ R.i) ▷ (U ⊗ X) = 𝟙 _ := by
    rw [whiskerRight_tensor, (componentSubcategory_retract R).1]
    simp
  refine ⟨h, ?_⟩
  rw [← cancel_mono (β_ (U ⊗ X) (𝟙_ C)).hom, BraidedCategory.braiding_naturality_right, h]
  simp

/-- The projection to the component. -/
def toCorner : C ⥤ Corner R where
  obj X := ⟨U ⊗ X, componentSubcategory_tensorLeft R X⟩
  map f := ObjectProperty.homMk (U ◁ f)
  map_id X := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id U X)
  map_comp f g := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_comp U f g)

/-- The comparison of the parts of two objects with the part of their tensor product. -/
def cornerμ (X Y : C) : (U ⊗ X) ⊗ U ⊗ Y ≅ U ⊗ X ⊗ Y where
  hom := (U ⊗ X) ◁ cornerι R Y ≫ (α_ U X Y).hom
  inv := (α_ U X Y).inv ≫ (U ⊗ X) ◁ ((λ_ Y).inv ≫ R.r ▷ Y)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, cornerι,
      componentSubcategory_leftUnitor_hom_inv, MonoidalCategory.whiskerLeft_id]
  inv_hom_id := by
    have h := ((componentSubcategory_iff_unitor (U ⊗ X)).1
      (componentSubcategory_tensorLeft R X)).2
    have h' := whiskerLeft_leftUnitor_conj (R.r ≫ R.i) (U ⊗ X) Y
    rw [h, id_whiskerRight, comp_whiskerRight, Category.assoc] at h'
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, cornerι, h',
      Category.id_comp, Iso.inv_hom_id]

@[reassoc]
theorem cornerμ_hom_cornerι (X Y : C) :
    (cornerμ R X Y).hom ≫ cornerι R (X ⊗ Y) = cornerι R X ⊗ₘ cornerι R Y := by
  rw [MonoidalCategory.tensorHom_def']
  simp [cornerμ, cornerι]

/-- The monoidal structure of the projection. -/
def cornerCore : (toCorner R).CoreMonoidal where
  εIso := ObjectProperty.isoMk _ (ρ_ U).symm
  μIso X Y := ObjectProperty.isoMk _ (cornerμ R X Y)
  μIso_hom_natural_left {X Y} f X' := ObjectProperty.hom_ext _ (by
    change (U ◁ f) ▷ (U ⊗ X') ≫ (cornerμ R Y X').hom = (cornerμ R X X').hom ≫ U ◁ (f ▷ X')
    rw [← cancel_mono (cornerι R (Y ⊗ X')), Category.assoc, Category.assoc, cornerι_naturality,
      cornerμ_hom_cornerι, cornerμ_hom_cornerι_assoc,
      MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Category.assoc,
      ← comp_whiskerRight_assoc, cornerι_naturality, ← comp_whiskerRight, whisker_exchange])
  μIso_hom_natural_right {X Y} X' f := ObjectProperty.hom_ext _ (by
    change (U ⊗ X') ◁ (U ◁ f) ≫ (cornerμ R X' Y).hom = (cornerμ R X' X).hom ≫ U ◁ (X' ◁ f)
    rw [← cancel_mono (cornerι R (X' ⊗ Y)), Category.assoc, Category.assoc, cornerι_naturality,
      cornerμ_hom_cornerι, cornerμ_hom_cornerι_assoc,
      MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, cornerι_naturality,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange])
  associativity X Y Z := ObjectProperty.hom_ext _ (by
    change (cornerμ R X Y).hom ▷ (U ⊗ Z) ≫ (cornerμ R (X ⊗ Y) Z).hom ≫ U ◁ (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (U ⊗ X) ◁ (cornerμ R Y Z).hom ≫ (cornerμ R X (Y ⊗ Z)).hom
    rw [← cancel_mono (cornerι R (X ⊗ Y ⊗ Z))]
    simp only [Category.assoc, cornerι_naturality, cornerμ_hom_cornerι, cornerμ_hom_cornerι_assoc]
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
      cornerμ_hom_cornerι, cornerμ_hom_cornerι, Category.id_comp, Category.id_comp,
      associator_naturality])
  left_unitality X := ObjectProperty.hom_ext _ (by
    change R.i ▷ (U ⊗ X) ≫ (λ_ (U ⊗ X)).hom =
      (ρ_ U).inv ▷ (U ⊗ X) ≫ (cornerμ R (𝟙_ C) X).hom ≫ U ◁ (λ_ X).hom
    rw [← cancel_mono (cornerι R X)]
    simp only [Category.assoc, cornerι_naturality, cornerμ_hom_cornerι_assoc]
    rw [← tensorHom_id (ρ_ U).inv, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    simp [cornerι, unitors_equal])
  right_unitality X := ObjectProperty.hom_ext _ (by
    change (U ⊗ X) ◁ R.i ≫ (ρ_ (U ⊗ X)).hom =
      (U ⊗ X) ◁ (ρ_ U).inv ≫ (cornerμ R X (𝟙_ C)).hom ≫ U ◁ (ρ_ X).hom
    rw [← cancel_mono (cornerι R X)]
    simp only [Category.assoc, cornerι_naturality, cornerμ_hom_cornerι_assoc]
    rw [← id_tensorHom _ (ρ_ U).inv, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]
    simp [cornerι, unitors_equal])

/-- The projection to the component is braided. -/
instance : (toCorner R).Braided where
  toMonoidal := (cornerCore R).toMonoidal
  braided X Y := ObjectProperty.hom_ext _ (by
    change (cornerμ R X Y).hom ≫ U ◁ (β_ X Y).hom = (β_ _ _).hom ≫ (cornerμ R Y X).hom
    rw [← cancel_mono (cornerι R (Y ⊗ X)), Category.assoc, Category.assoc, cornerι_naturality,
      cornerμ_hom_cornerι, cornerμ_hom_cornerι_assoc, BraidedCategory.braiding_naturality])

variable [Preadditive C] [MonoidalPreadditive C]

instance : (toCorner R).Additive :=
  ⟨ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add ..)⟩

instance (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] : (toCorner R).Linear k :=
  ⟨fun f r => ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul U r f)⟩

end FurtherProofs.MultifusionClassification
