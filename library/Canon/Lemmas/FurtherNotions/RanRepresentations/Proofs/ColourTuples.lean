import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UnderSpectral
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.WholeColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSystems
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadVertices

/-!
# The tuples of points of representations over diagonals

A point of representations over a diagonal of Hecke colours is a map to a prestack `W` from the
formal neighbourhood of a tuple of points of the curve, labelled by the target.  Labels that map to
those of the target have a tuple of points, on whose neighbourhood the map restricts.  These points
of the prestacks `W` spread over the powers of the curve are natural, and have the same finite
subset of the curve.

## Main definitions and results

* `FurtherNotions.LabelSet.spreadDiagram`: the spread prestacks, with
  `FurtherNotions.LabelSet.toRanSpread` to the one over the Ran space.
* `FurtherNotions.LabelSet.targetPoints`: the points of representations in them.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsTheory.RanTuples LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions.LabelSet

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The map of labels. -/
abbrev labelMap {I J : LabelSet.{u}} (f : I ⟶ J) (i : Labels.{u} I.last) : Labels.{u} J.last :=
  ⟨f.1 i.down⟩

/-- It is surjective. -/
theorem surjective_labelMap {I J : LabelSet.{u}} (f : I ⟶ J) :
    Function.Surjective (labelMap f) := fun i =>
  let ⟨j, hj⟩ := f.2 i.down
  ⟨⟨j⟩, ULift.ext _ _ hj⟩

/-- **The prestacks spread over the powers of the curve**, with the restrictions along
diagonals. -/
def spreadDiagram : (ULiftHom.{u + 1} LabelSet.{u})ᵒᵖ ⥤ SSet.{u + 1} where
  obj I := Prestack.dgPoints (spreadPrestack X W (Labels (ULiftHom.objDown I.unop).last))
  map f := Prestack.dgPointsMap (spreadDiagonal X W (labelMap (ULiftHom.down.map f.unop)))
  map_id _ := (congrArg Prestack.dgPointsMap (spreadDiagonal_id X W)).trans
    (Prestack.dgPointsMap_id _)
  map_comp f f' := (congrArg Prestack.dgPointsMap (spreadDiagonal_comp X W
    (labelMap (ULiftHom.down.map f'.unop)) (labelMap (ULiftHom.down.map f.unop)))).trans
      (Prestack.dgPointsMap_comp _ _)

/-- They restrict the one over the Ran space. -/
def toRanSpread : spreadDiagram X W ⟶ (Functor.const (ULiftHom.{u + 1} LabelSet.{u})ᵒᵖ).obj
    (Prestack.dgPoints (ranSpread X W) : SSet.{u + 1}) where
  app I := Prestack.dgPointsMap (spreadRange X W (Labels (ULiftHom.objDown I.unop).last))
  naturality _ _ f := (Prestack.dgPointsMap_comp _ _).symm.trans ((congrArg Prestack.dgPointsMap
    (spreadDiagonal_spreadRange X W (surjective_labelMap (ULiftHom.down.map f.unop)))).trans
      (Category.comp_id _).symm)

/-- The points of representations over diagonals, over the Ran space. -/
def toRan : imagePoints toColour.{u} (colourOperations X W) ⟶ Prestack.dgPoints (ranSpread X W) :=
  colourMarks.toRan X W keepsAllLabels ≫ Prestack.dgPointsMap (markedSpread.toSpread X W _)

variable (I : LabelSet.{u})

/-- Their graphs count. -/
theorem seesCluster : SeesCluster (besideUnder toColour I) where
  seesGraphs x := colourMarks.seesCluster.seesGraphs x.operation
  sameCluster x := colourMarks.seesCluster.sameCluster x.operation

/-- The labels, as marks. -/
def underMarks : OutputMarks (besideUnder toColour I) (Labels.{u} I.last) where
  mark x i := (ColourMarks.besideAt x.operation).labelEquiv.symm (x.map.1 i.down)
  outputSlotLabel_mark {x x'} f i := by
    refine ((Equiv.symm_apply_eq _).2 ?_).symm
    refine ((ColourOperation.labelEquiv_outputSlotLabel (besideOperation.map
      ((InfinityCat.Operation.along toColour FactorisationOperad.toFinPtd).map f.1)) _).trans
        ?_).symm
    refine (congrArg (FactorisationOperation.labelMap _)
      ((ColourMarks.besideAt x'.operation).labelEquiv.apply_symm_apply _)).trans ?_
    exact congrArg (fun h : I ⟶ x.operation.tgt => h.1 i.down) f.2

/-- All labels of the targets are marked. -/
theorem surjective_underMarks (x : OperationUnder (toColour.{u} ⋙ FactorisationOperad.toFinPtd) I) :
    Function.Surjective ((underMarks I).mark x) :=
  (ColourMarks.besideAt x.operation).labelEquiv.symm.surjective.comp fun i =>
    let ⟨j, hj⟩ := x.map.2 i
    ⟨⟨j⟩, hj⟩

/-- The points on the formal neighbourhoods of the labels. -/
def underSpread : underPoints toColour.{u} (colourOperations X W) I ⟶
    Prestack.dgPoints (spreadPrestack X W (Labels.{u} I.last)) :=
  spreadPoint (underSpectral toColour I X W)
    (markedTuple (underSpectral_operations toColour I X W) (underMarks I))
    ((seesCluster I).seesGraph (underSpectral_operations toColour I X W) (underMarks I))

variable {I} {J : LabelSet.{u}} (f : I ⟶ J)

/-- They are natural in the labels. -/
theorem precomp_underSpread : underPoints.precomp (colourOperations X W) f ≫ underSpread X W I =
    underSpread X W J ≫ Prestack.dgPointsMap (spreadDiagonal X W (labelMap f)) := by
  have hP := precomp_underSpectral (g := toColour.{u}) X W f
  let d := underPoints.precomp (g := toColour.{u}) (colourOperations X W) f
  have h₀ := (seesCluster I).seesGraph (underSpectral_operations toColour I X W) (underMarks I)
  have h₁ := (seesCluster J).seesGraph (underSpectral_operations toColour J X W) (underMarks J)
  have hc : d ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (OperationUnder.precomp f) :=
    pullback.lift_fst _ _ _
  have h₂ : (d ≫ pullback.fst _ _) ≫ nerveMap (besideUnder toColour I) =
      (d ≫ underSpectral toColour I X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (underSpectral_operations toColour I X W)).trans
      (Category.assoc _ _ _).symm)
  have e : d ≫ markedTuple (underSpectral_operations toColour I X W) (underMarks I) =
      markedTuple (underSpectral_operations toColour J X W) (underMarks J) ≫
        Prestack.Hom.points (tuplesDiagonal X (labelMap f)) := by
    have hq : d ≫ underSpectral toColour I X W ≫ dgPointTuples X W = underSpectral toColour J X W ≫
        dgPointTuples X W := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ dgPointTuples X W) hP)
    refine (comp_markedTuple _ _ _ h₂).trans ((markedTuple_congr hc hq h₂
      (by rw [← hc, ← hq]; exact h₂)).trans (Eq.symm ?_))
    exact markedTuple_tuplesDiagonal _ _ (labelMap f) fun _ _ => rfl
  exact (spreadPoint_comp _ _ h₀ _ (h₀.restrict _)).symm.trans
    ((spreadPoint_congr _ (h₁.diagonal _) hP e).trans (spreadPoint_diagonal h₁ _))

variable (I)

/-- They have the finite subsets of the points. -/
theorem underSpread_spreadRange :
    underSpread X W I ≫ Prestack.dgPointsMap (spreadRange X W (Labels.{u} I.last)) =
      underPoints.toImage _ I ≫ toRan X W := by
  let d := underPoints.toImage (g := toColour.{u}) (colourOperations X W) I
  have h₀ := (seesCluster I).seesGraph (underSpectral_operations toColour I X W) (underMarks I)
  have h₁ := colourMarks.seesCluster.seesSubset (ColourMarks.imageSpectral_operations X W)
    colourMarks.outputMarks keepsAllLabels
  have hr : spreadRange X W (Labels.{u} I.last) =
      spreadMarked X W (PEmpty.elim : PEmpty.{u + 1} → _) ≫ markedSpread.toSpread X W _ :=
    (markedSpread.lift_toSpread _ _ _).symm
  have e : markedTuple (underSpectral_operations toColour I X W) (underMarks I) ≫
      Prestack.Hom.points (tupleMarked X (PEmpty.elim : PEmpty.{u + 1} → _)) =
        d ≫ markedSubset (ColourMarks.imageSpectral_operations X W) colourMarks.outputMarks
          keepsAllLabels := by
    have h₂ : (d ≫ pullback.fst _ _) ≫ nerveMap (ColourMarks.besideAlong toColour) =
        (d ≫ ColourMarks.imageSpectral toColour X W ≫ dgPointTuples X W) ≫
          (heckeTuples X).hom ≫ fst _ _ := by
      rw [Category.assoc, ColourMarks.imageSpectral_operations]
      simp only [Category.assoc]
    refine (markedTuple_tupleMarked (c' := d ≫ pullback.fst _ _) (m' := colourMarks.outputMarks)
      _ ?_ _ (fun _ i => i.elim) keepsAllLabels fun v => ?_).trans ((markedSubset_congr rfl
        (Category.assoc _ _ _) _ h₂).trans (comp_markedSubset _ _ _ d h₂).symm)
    · exact h₂.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) (Category.assoc _ _ _).symm)
    · exact surjective_underMarks I _
  rw [hr, Prestack.dgPointsMap_comp, ← Category.assoc, toRan, ← Category.assoc]
  refine congrArg (· ≫ Prestack.dgPointsMap (markedSpread.toSpread X W _)) ?_
  exact (markedPoint_tupleMarked h₀ _).symm.trans ((markedPoint_congr (h₀.tupleMarked _)
    (h₁.restrict d) rfl e).trans (markedPoint_comp _ _ h₁ d _))

/-- **The points of representations over diagonals**, on the neighbourhoods of further labels. -/
def targetPoints : TargetPoints (toRan X W) (toRanSpread X W) where
  map I := underSpread X W I
  precomp_map f := precomp_underSpread X W f
  map_desc I := underSpread_spreadRange X W I

end FurtherNotions.LabelSet

end
