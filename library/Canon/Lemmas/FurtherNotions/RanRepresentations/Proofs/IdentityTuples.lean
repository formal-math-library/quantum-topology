import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ColourTuples
import Canon.Lemmas.FurtherNotions.RanRepresentations.VertexPoints

/-!
# The tuples of points of representations over identities

Over the identity of a Hecke colour with one cluster of labels the points of representations, on the
formal neighbourhood of the tuple of all labels, are the points by which the quasi-coherent sheaves
on the spread prestack are the representations of this colour.

## Main results

* `FurtherNotions.LabelSet.colourIdentity_underSpread`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsTheory.RanTuples LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions.LabelSet

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (I : LabelSet.{u})

/-- The points over the identity of a colour. -/
abbrev colourIdentity : colourPoints X W I.last ⟶
    underPoints toColour.{u} (colourOperations X W) I :=
  identityUnder (g := toColour.{u}) (colourOperations X W) I (0 : Fin 1)

/-- Their tuples. -/
abbrev identityTuple : colourPoints X W I.last ⟶ (tuplesDeRham X (Labels.{u} I.last)).points :=
  colourTuple X W (κ := InfinityCat.Operation.identity (toColour.{u}.obj I) (0 : Fin 1))
    (colourMarks.cluster I (0 : Fin 1)) (oneLabels I.last true)

/-- Their spectral points. -/
private theorem colourIdentity_underSpectral : colourIdentity X W I ≫ underSpectral toColour I X W =
    SatakeTheory.identityPoints (g := toColour.{u}) (colourOperations X W) I (0 : Fin 1) ≫
      ColourMarks.imageSpectral toColour X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ColourMarks.imageSpectral toColour X W)
    (identityUnder_toImage (g := toColour.{u}) (colourOperations X W) I (0 : Fin 1)))

/-- They are tuples of points of the curve. -/
private theorem colourIdentity_tuples :
    colourIdentity X W I ≫ underSpectral toColour I X W ≫ dgPointTuples X W =
      identityTuple X W I ≫ labelledTuples X
        (colourMarks.seesCluster.sameCluster (ColourMarks.identityOf toColour I (0 : Fin 1)))
        (ColourMarks.identityLabels (g := toColour.{u}) I (0 : Fin 1) (oneLabels I.last true)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointTuples X W)
    (colourIdentity_underSpectral X W I)).trans ((Category.assoc _ _ _).trans
      (colourMarks.identityPoints_labelledTuples I (0 : Fin 1) (oneLabels I.last true))))

/-- These tuples have all labels. -/
private theorem colourIdentity_markedTuple :
    colourIdentity X W I ≫ markedTuple (underSpectral_operations toColour I X W) (underMarks I) =
      identityTuple X W I := by
  have h : (colourIdentity X W I ≫ pullback.fst _ _) ≫ nerveMap (besideUnder toColour I) =
      (colourIdentity X W I ≫ underSpectral toColour I X W ≫ dgPointTuples X W) ≫
        (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (colourIdentity X W I ≫ ·)
      (underSpectral_operations toColour I X W)).trans (Category.assoc _ _ _).symm)
  refine (comp_markedTuple _ _ _ h).trans ((markedTuple_labelledTuples h (underMarks I)
    (c₀ := identityObject (g := toColour.{u}) I (0 : Fin 1)) _ _ (pullback.lift_fst _ _ _)
      (colourIdentity_tuples X W I)).trans ?_)
  have e : ColourMarks.identityLabels (g := toColour.{u}) I (0 : Fin 1) (oneLabels I.last true) ∘
      (underMarks I).mark (identityObject (g := toColour.{u}) I (0 : Fin 1)) = id :=
    funext fun i => congrArg (oneLabels I.last true) ((ColourMarks.besideAt
      (ColourMarks.identityOf toColour.{u} I (0 : Fin 1))).labelEquiv.apply_symm_apply i.down)
  exact (congrArg (identityTuple X W I ≫ Prestack.Hom.points ·)
    ((congrArg (tuplesDiagonal X) e).trans (tuplesDiagonal_id X))).trans (Category.comp_id _)

/-- **The points over the identity of a colour** are those of sheaves on the spread prestack. -/
theorem colourIdentity_underSpread :
    colourIdentity X W I ≫ underSpread X W I = colourPoints.toDgPoints X W I.last := by
  have h := (seesCluster I).seesGraph (underSpectral_operations toColour I X W) (underMarks I)
  refine (spreadPoint_comp _ _ h (colourIdentity X W I) (h.restrict _)).symm.trans
    ((spreadPoint_congr _ (colourMarks.seesGraph_identityPoints I (0 : Fin 1)
      (oneLabels I.last true)) (colourIdentity_underSpectral X W I)
        (colourIdentity_markedTuple X W I)).trans ?_)
  exact (colourMarks.spreadPoint_identityPoints I (0 : Fin 1) (oneLabels I.last true)).trans
    (colourSpread_oneOperation X W I.last)

end FurtherNotions.LabelSet

end
