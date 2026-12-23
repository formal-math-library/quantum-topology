import Canon.Other.Proofs.Category.FormalSeries.Category
import Canon.Published3.Category.FormalExtension

/-!
# Formal power series of morphisms

The category `Canon.FormalSeriesCat C` has the objects of `C` and formal power series of morphisms
of `C` as morphisms.  It is the underlying category of the tensor category of any formal deformation
of `C`.

## Main definitions and results

* `equivalence`: the isomorphism between the two categories.
* `map_const`: it carries constant series to constant series.
* `map_whiskerLeft`, `map_whiskerRight`: it carries the tensor product of a series with an object to
  that of the tensor category of any formal deformation.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.FormalSeries

section

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The two categories of formal power series over `C` are isomorphic: the isomorphism is the
identity on objects and on coefficients. -/
def equivalence : Canon.FormalSeriesCat C ≌ FormalExt C where
  functor :=
    { obj := fun X => FormalExt.of X.obj
      map := fun f n => Canon.FormalSeriesCat.coeff f n }
  inverse :=
    { obj := fun X => Canon.FormalSeriesCat.of (FormalExt.as X)
      map := fun f n => f n }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 (FormalExt.of X.obj))

variable {C}

/-- **Constant series.**  The constant series of a morphism is its image under the inclusion of `C`
in the category of formal power series. -/
theorem map_const {X Y : C} (f : X ⟶ Y) :
    (equivalence C).functor.map (Canon.FormalSeriesCat.const f) =
      (FormalExtension.inclusion C).map f :=
  rfl

end

variable (K : Type w) [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] (D : FormalDeformation C)

/-- **Tensoring with an object on the left.**  It is the tensor product of the tensor category of
any formal deformation of `C`. -/
theorem map_whiskerLeft (W : C) {X Y : Canon.FormalSeriesCat C} (f : X ⟶ Y) :
    (equivalence C).functor.map (Canon.FormalSeriesCat.whiskerLeft W f) =
      (FormalExtension.tensorCategory K D).monoidalCategory.whiskerLeft (FormalExt.of W)
        ((equivalence C).functor.map f) :=
  rfl

/-- **Tensoring with an object on the right.** -/
theorem map_whiskerRight {X Y : Canon.FormalSeriesCat C} (f : X ⟶ Y) (W : C) :
    (equivalence C).functor.map (Canon.FormalSeriesCat.whiskerRight f W) =
      (FormalExtension.tensorCategory K D).monoidalCategory.whiskerRight
        ((equivalence C).functor.map f) (FormalExt.of W) :=
  rfl

end Published3.Links.FormalSeries
