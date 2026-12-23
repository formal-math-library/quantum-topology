import Canon.Lemmas.SharedLemmasB.Proofs.DrinfeldCentre
import Canon.Other.Proofs.Lemmas.Category.Center.PairCogenerated
import Canon.Published3.Category.PairFunctor

/-!
# Pairs in the Drinfeld centre of a braided category

`Canon.DrinfeldCenter.pairObj x y` is the product in the Drinfeld centre of `x`, crossed by the
braiding, with `y`, crossed by the inverse braiding. It is the value at `(x, y)` of the official
canonical functor `Published3.DrinfeldCenter.pairFunctor`, and `pairMap` is this functor on
morphisms. The two parts of the library have one Drinfeld centre (`SharedLemmasB.DrinfeldCentre.eq_bundle`), so
that the objects can be compared by equality.

## Main results

* `Published3.Links.CentrePairs.pairObj_eq`, `pairMap_eq`: the objects and the morphisms agree.
* `Published3.Links.CentrePairs.eq_pairFunctor`: the monoidal functors agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon.DrinfeldCenter

universe v u

namespace Published3.Links.CentrePairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The pairs agree**: the product of `x`, crossed by the braiding, with `y`, crossed by the
inverse braiding, is the value of the official canonical functor. -/
theorem pairObj_eq (x y : C) :
    pairObj x y = (Published3.DrinfeldCenter.pairFunctor C).obj (x, y) :=
  rfl

/-- **The pairs of morphisms agree**: they are the values of the official canonical functor. -/
theorem pairMap_eq {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') :
    pairMap f g = (Published3.DrinfeldCenter.pairFunctor C).map (Prod.mkHom f g) :=
  rfl

variable (C) in
/-- **The canonical functors agree**, with their monoidal structures: the functor of two variables
with the values `pairObj x y` is the official one. -/
theorem eq_pairFunctor :
    (⟨(quantumDoubleFunctor C).toFunctor, inferInstance⟩ :
      (F : C × C ⥤ Canon.DrinfeldCenter C) × F.Monoidal) =
      ⟨Published3.DrinfeldCenter.pairFunctor C, Published3.DrinfeldCenter.monoidalPairFunctor C⟩ :=
  rfl

end Published3.Links.CentrePairs
