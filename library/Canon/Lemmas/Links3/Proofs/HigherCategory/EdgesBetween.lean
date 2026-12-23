import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.Links3.SegalSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgesBetweenMap

/-!
# Edges between two objects of a simplicial space

The edges between two objects `x` and `y` of a simplicial space `X` form the mapping space from `x`
to `y` in the sense of `Published3.SegalSpace.mappingSpace`, and the maps that a map of simplicial
spaces induces on them agree.

## Main results

* `Published3.Links.EdgesBetween.edgesBetween_eq_level`
* `Published3.Links.EdgesBetween.edgesBetweenMap_comp_edgesIso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3.SegalSpace

namespace Published3.Links.EdgesBetween

variable {X Y : Canon.SimplicialSpace.{u}} (k : (Fin 0 → SimplexCategory)ᵒᵖ)

/-- The level `(0, k)` of the 1-uple simplicial space of `X` is the space of objects, and the image
of an object in it is this object. -/
theorem objectImage_ofSimplicial (x : (X _⦋0⦌) _⦋0⦌) :
    objectImage (ofSimplicial.obj X) x k = x := by
  obtain rfl : k = op (zeroIndex 0) := Subsingleton.elim _ _
  exact ofSimplicial_objZero X x

/-- The edges between two objects are the mapping space between them. -/
theorem edgesBetween_eq_level (x y : (X _⦋0⦌) _⦋0⦌) :
    Canon.SimplicialSpace.edgesBetween x y =
      chainSpace.level (ofSimplicial.obj X) (a := 1) ![x, y] k :=
  (congrArg₂ X.mappingSpace (objectImage_ofSimplicial k x).symm
    (objectImage_ofSimplicial k y).symm).trans
      (level_pair (X := ofSimplicial.obj X) x y k).symm

/-- The edges between two objects, as the only level of the mapping space between them. -/
def edgesIso (x y : (X _⦋0⦌) _⦋0⦌) :
    (Canon.SimplicialSpace.edgesBetween x y : SSet.{u}) ≅
      (mappingSpace (ofSimplicial.obj X) x y).obj k :=
  SSet.Subcomplex.eqToIso (edgesBetween_eq_level k x y)

/-- The map on edges induced by a map `f` of simplicial spaces is the map of mapping spaces. -/
theorem edgesBetweenMap_comp_edgesIso (f : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) :
    Canon.SimplicialSpace.edgesBetweenMap f x y ≫ (edgesIso k _ _).hom =
      (edgesIso k x y).hom ≫ (chainSpace.map (X := ofSimplicial.obj X) (Y := ofSimplicial.obj Y)
        (ofSimplicial.map f) (a := 1) (x := ![x, y])
        (y := ![(f.app _).app _ x, (f.app _).app _ y]) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).app k :=
  rfl

end Published3.Links.EdgesBetween
