import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleSections

/-!
# Quasi-coherent sheaves on tuples of prestacks

A tuple of prestacks `(X i)` has the quasicategory of the coCartesian sections of modules on the
points of the tuple: at an affine with a simplicial algebra and a pointed map out of the
positions, the tensor products over the fibres of the pullbacks of sheaves on the entries.  A map
of tuples pulls back and tensors, and does so strictly functorially.

## Main definitions

* `DerivedGeometry.Prestack.simplicialPointsOver`: simplicial points, over simplicial algebras.
* `DerivedGeometry.Prestack.tupleSheaves k`: the functor of a tuple.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The simplicial points of a prestack, over simplicial algebras. -/
def simplicialPointsOver :
    Prestack k ⥤ Over (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) where
  obj Y := Over.mk (simplicialPointsOf.algebra Y)
  map f := Over.homMk (simplicialPointsMap f) (simplicialPointsMap_algebra f)
  map_id Y := Over.OverMorphism.ext (simplicialPointsMap_id Y)
  map_comp f g := Over.OverMorphism.ext (simplicialPointsMap_comp f g)

/-- Quasi-coherent sheaves on tuples of prestacks: a strict functor, a map of tuples acting by
pullback along its maps back and tensor product over its fibres. -/
def tupleSheaves : PointedTuple (Prestack k) ⥤ SSet.{u + 1} :=
  PointedTuple.mapFunctor (simplicialPointsOver k) ⋙
    PointedTuple.tupleSections (simplicialModuleFamilyProj k)

variable {k}

/-- The sheaves on a tuple form a quasicategory. -/
theorem quasicategory_tupleSheaves (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (X : PointedTuple (Prestack k)) : SSet.Quasicategory ((tupleSheaves k).obj X) :=
  PointedTuple.quasicategory_tupleSections _ hq.1 _

end DerivedGeometry.Prestack
