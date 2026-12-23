import Canon.Lemmas.HigherCat.IteratedSpans.PointedObjects
import Canon.Lemmas.HigherCat.UniversalFibration

/-!
# Spaces as objects of iterated spans

The space of objects of the iterated spans of spaces is the ∞-groupoid of spaces.  Forgetting the
base points of pointed spaces as objects is forgetting the points of their iterated spans.

## Main definitions

* `HigherCat.KanSpace.toObjects n`, `HigherCat.PointedSpace.toObjects n`: the ∞-groupoids of spaces
  and of pointed spaces, in the spaces of objects of the iterated spans.

## Main results

* `HigherCat.KanSpace.isWeakEquivalence_toObjects`: the objects are the spaces.
* `HigherCat.PointedSpace.toObjects_forgetPoint`: the points of the objects are the base points.
-/

open CategoryTheory Simplicial Opposite Supplements
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

noncomputable section

namespace HigherCat

namespace KanSpace

/-- A space as a diagram with one object. -/
def toDiagram : KanSpace ⥤ EquivalenceCategory (IsSpanObject (∅ : Set (Fin 1))) where
  obj X := ⟨(Functor.const _).obj X.space, fun _ => X.kanComplex, fun _ h => h.elim⟩
  map f := ⟨(Functor.const _).map f.1, fun _ => f.2⟩

/-- The space of a diagram with one object. -/
def ofDiagram : EquivalenceCategory (IsSpanObject (∅ : Set (Fin 1))) ⥤ KanSpace where
  obj G := ⟨G.diagram.obj 0, G.property.1 0⟩
  map f := ⟨f.1.app 0, f.2 0⟩

/-- Diagrams with one object are spaces. -/
theorem isWeakEquivalence_nerveMap_toDiagram : IsWeakEquivalence (nerveMap toDiagram) :=
  isWeakEquivalence_nerveMap_of_zigzag _ ofDiagram (Zigzag.refl _) (Zigzag.of_hom
    { app G := ⟨{ app r := G.diagram.map (homOfLE (Fin.zero_le r))
                  naturality r r' f := (Category.id_comp _).trans (G.diagram.map_comp _ f) },
        fun r => by
          obtain rfl : r = 0 := Subsingleton.elim _ _
          exact (congrArg IsWeakEquivalence (G.diagram.map_id 0)).mpr (isWeakEquivalence_id _)⟩
      naturality _ _ f := Subtype.ext (NatTrans.ext (funext fun _ => (f.1.naturality _).symm)) })

/-- The spaces, in the space of objects of their iterated spans. -/
def toObjects (n : ℕ) :
    kanReplacement.obj (nerve KanSpace) ⟶ ((spaceSpans n).obj (1 : ℕ)).core :=
  kanReplacement.map (nerveMap (toDiagram ⋙ spanObjects ∅))

/-- **The objects of the iterated spans of spaces** are the spaces. -/
theorem isWeakEquivalence_toObjects (n : ℕ) : IsWeakEquivalence (toObjects n) :=
  .of_comp_left (isWeakEquivalence_kanReplacementUnit_app _)
    ((congrArg IsWeakEquivalence (kanReplacementUnit.naturality _)).mp
      ((isWeakEquivalence_nerveMap_toDiagram.comp isWeakEquivalence_nerveMap_spanObjects).comp
        (isWeakEquivalence_kanReplacementUnit_app _)))

end KanSpace

namespace PointedSpace

/-- The pointed spaces, in the space of objects of their iterated spans. -/
def toObjects (n : ℕ) :
    kanReplacement.obj (nerve PointedSpace) ⟶ ((pointedSpans n).obj (1 : ℕ)).core :=
  kanReplacement.map (nerveMap (toDiagram ⋙ spanObjects {0}))

/-- This is the map from the nerve of the pointed spaces. -/
theorem unit_toObjects (n : ℕ) : kanReplacementUnit.app _ ≫ toObjects n = toCore n :=
  (kanReplacementUnit.naturality _).symm

/-- The objects of the iterated spans of pointed spaces are the pointed spaces. -/
theorem isWeakEquivalence_toObjects (n : ℕ) : IsWeakEquivalence (toObjects n) :=
  .of_comp_left (isWeakEquivalence_kanReplacementUnit_app _)
    ((congrArg IsWeakEquivalence (unit_toObjects n)).mpr (isWeakEquivalence_toCore n))

/-- Pointed spaces without their base points are the objects without their points. -/
theorem toObjects_forgetPoint (n : ℕ) :
    toObjects n ≫ ((forgetPoint n).app (1 : ℕ)).app (op (zeroIndex n)) =
      kanReplacement.map (nerveMap forget) ≫ KanSpace.toObjects n :=
  (kanReplacement.map_comp _ _).symm.trans
    (kanReplacement.map_comp (nerveMap forget) (nerveMap (KanSpace.toDiagram ⋙ spanObjects ∅)))

end PointedSpace

end HigherCat

end
