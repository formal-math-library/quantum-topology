/-
Complexes between numbers of points as complexes up to homotopy.
-/
import Canon.FoamCategories.Kirby.LocalMove
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The classes of the complexes of a hom category

The hom categories of the bicategory of complexes of tangles are full subcategories of the
homotopy categories in which satellite functors take their values.

## Main definitions

* `FoamCat.TangleBicat.homClasses`: the inclusion, additive and linear.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat.TangleBicat

/-- **The inclusion of a hom category** in the category of complexes up to homotopy. -/
def homClasses (k : Type) [CommRing k] (x y : TangleBicat k) :
    (x ⟶ y) ⥤ TangleHomotopyCategory k (x.points + y.points) where
  obj X := toHtpy.obj X.1
  map f := f

variable {k : Type} [CommRing k] (x y : TangleBicat k)

/-- The inclusion is additive. -/
instance homClasses_additive : (homClasses k x y).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

/-- The inclusion is linear. -/
instance homClasses_linear : (homClasses k x y).Linear k :=
  ⟨fun {_ _} _ _ => rfl⟩

end FoamCat.TangleBicat

end
