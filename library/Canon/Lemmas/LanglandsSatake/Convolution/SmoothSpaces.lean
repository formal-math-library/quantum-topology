import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Smooth spaces with smooth maps

The category of smooth schemes over a field with smooth maps has the products of schemes as a
bifunctor, and inverse images of D-modules along its maps are exact. It is the category of spaces
over which the classes of convolution are multiplied.

## Main definitions

* `LanglandsSatake.SmoothSpace`, `LanglandsSatake.SmoothSpace.prodBifunctor`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

/-- A scheme smooth over a field. -/
structure SmoothSpace (k : Type u) [Field k] where
  /-- The scheme over the field. -/
  toOver : Over (Spec (CommRingCat.of k))
  smooth : Smooth toOver.hom

namespace SmoothSpace

variable {k : Type u} [Field k]

instance (X : SmoothSpace k) : Smooth X.toOver.hom := X.smooth

/-- The smooth maps. -/
@[ext]
structure Hom (X Y : SmoothSpace k) where
  /-- The map over the field. -/
  map : X.toOver ⟶ Y.toOver
  smooth : Smooth map.left

instance category : Category (SmoothSpace k) where
  Hom := Hom
  id X := ⟨𝟙 X.toOver, inferInstanceAs (Smooth (𝟙 X.toOver.left))⟩
  comp f g := ⟨f.map ≫ g.map,
    have := f.smooth
    have := g.smooth
    inferInstanceAs (Smooth (f.map.left ≫ g.map.left))⟩

@[ext]
theorem hom_ext {X Y : SmoothSpace k} {f g : X ⟶ Y} (h : f.map = g.map) : f = g :=
  Hom.ext h

@[simp]
theorem id_map (X : SmoothSpace k) : Hom.map (𝟙 X) = 𝟙 X.toOver :=
  rfl

@[simp]
theorem comp_map {X Y Z : SmoothSpace k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map :=
  rfl

instance smooth_map {X Y : SmoothSpace k} (f : X ⟶ Y) : Smooth f.map.left :=
  f.smooth

/-- The product of two smooth spaces. -/
abbrev prod (X Y : SmoothSpace k) : SmoothSpace k where
  toOver := X.toOver ⨯ Y.toOver
  smooth :=
    have := isMultiplicative_smooth.{u}
    have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
    ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _ X.smooth Y.smooth

/-- The product of two smooth maps. -/
abbrev prodMap {X X' Y Y' : SmoothSpace k} (f : X ⟶ X') (g : Y ⟶ Y') :
    X.prod Y ⟶ X'.prod Y' :=
  ⟨Limits.prod.map f.map g.map,
    have := isMultiplicative_smooth.{u}
    prop_prod_map_left @Smooth.{u} _ _ f.smooth g.smooth⟩

/-- The products, as a bifunctor. -/
@[simps]
def prodBifunctor : SmoothSpace k ⥤ SmoothSpace k ⥤ SmoothSpace k where
  obj X :=
    { obj := X.prod
      map := fun g => prodMap (𝟙 X) g
      map_id := fun _ => hom_ext (by simp)
      map_comp := fun _ _ => hom_ext (by simp) }
  map f :=
    { app := fun Y => prodMap f (𝟙 Y)
      naturality := fun _ _ _ => hom_ext (by simp) }
  map_id _ := by
    ext Y : 3
    simp
  map_comp _ _ := by
    ext Y : 3
    simp

variable [CharZero k]

/-- Inverse image along a smooth map of smooth spaces preserves finite limits. -/
theorem preservesFiniteLimits_pullback {X Y : SmoothSpace k} (f : X ⟶ Y) :
    PreservesFiniteLimits (transferBimodule f.map).sheafTensorOnSheaves :=
  preservesFiniteLimits_transferPullback f.map

/-- Inverse image along a smooth map of smooth spaces preserves finite colimits. -/
theorem preservesFiniteColimits_pullback {X Y : SmoothSpace k} (f : X ⟶ Y) :
    PreservesFiniteColimits (transferBimodule f.map).sheafTensorOnSheaves :=
  preservesFiniteColimits_transferPullback f.map

end SmoothSpace

end LanglandsSatake
