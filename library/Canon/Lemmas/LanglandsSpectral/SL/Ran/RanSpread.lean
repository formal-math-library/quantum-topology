import Canon.DerivedGeometry.PrestackProduct
import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.InfinityCat.MappingBaseChangePullback
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanIncidence

/-!
# A prestack spread over the Ran space

The prestack `W_Ran` has as points a finite subset of points of a curve and a map to `W` from the
de Rham stack of its formal neighbourhood (Gaitsgory, *Outline of the proof of the geometric
Langlands conjecture for GL₂*, 4.2).  Restriction of maps out of `X_dR` is evaluation, and along
the maps taking entries the two give `W_{X^ι}` and the restrictions to tuples, strictly.

## Main definitions and results

* `LanglandsSpectral.ranSpread X W`: the prestack.
* `LanglandsSpectral.ranEvaluation X W`: evaluation on `Maps(X_dR, W) × Ran X`.
* `LanglandsSpectral.spreadRange X W ι`, `LanglandsSpectral.withTuplesRange X W ι`: the maps from
  the terms at tuples, with `LanglandsSpectral.isPullback_spreadRange`,
  `LanglandsSpectral.restrictToTuple_spreadRange`,
  `LanglandsSpectral.spreadDiagonal_spreadRange` and
  `LanglandsSpectral.tupleChange_withTuplesRange`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ι : Type u) [Finite ι] [Nonempty ι]

/-- The target pulled back to the Ran space. -/
abbrev targetOverRan : Over (Prestack.ranSpace X).points :=
  (Over.pullback (Prestack.ranSpace X).proj).obj W.obj

/-- The prestack spread over the Ran space. -/
def ranSpread : Prestack k :=
  ⟨(Over.map (Prestack.ranSpace X).proj).obj
      (mappingFibration (ranIncidence X) (targetOverRan X W)),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (mappingFibration.leftFibrations_hom (S := (Prestack.ranSpace X).points)
        (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property))
      (Prestack.ranSpace X).property⟩

/-- The finite subset of a point of the spread prestack. -/
def ranSpreadProj : ranSpread X W ⟶ Prestack.ranSpace X :=
  ObjectProperty.homMk (Over.homMk (mappingFibration _ _).hom rfl)

/-- Taking entries has unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_tupleRange :
    IsDiscreteLeftFibration (Prestack.Hom.points (tupleRange X ι)) := by
  refine (Prestack.isDiscreteLeftFibration_functorDeRham
    (finiteSubsets (Prestack.algebraPoints X))).of_comp ?_
  exact (congrArg IsDiscreteLeftFibration (Prestack.Hom.points_proj (tupleRange X ι))).mpr
    (isDiscreteLeftFibration_nerveElements _ _)

/-- The incidence over the Ran space pulled back to tuples is theirs. -/
def incidencePullback :
    (Over.pullback (Prestack.Hom.points (tupleRange X ι))).obj (ranIncidence X) ⟶
      incidenceDeRham X ι :=
  Over.homMk (isPullback_incidenceRange X ι).isoPullback.inv
    (IsPullback.isoPullback_inv_snd _)

instance : IsIso (incidencePullback X ι) :=
  have : IsIso ((Over.forget _).map (incidencePullback X ι)) :=
    inferInstanceAs (IsIso (isPullback_incidenceRange X ι).isoPullback.inv)
  isIso_of_reflects_iso _ (Over.forget _)

/-- The target over tuples to that over the Ran space. -/
def targetRange :
    (Over.map (Prestack.Hom.points (tupleRange X ι))).obj (targetOverTuples X W ι) ⟶
      targetOverRan X W :=
  Over.homMk (pullback.lift (pullback.fst W.proj (tuplesDeRham X ι).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points (tupleRange X ι))
      (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition))
    (pullback.lift_snd _ _ _)

/-- The map `W_{X^ι} ⟶ W_Ran`. -/
def spreadRange : spreadPrestack X W ι ⟶ ranSpread X W :=
  ObjectProperty.homMk (Over.homMk
    (mappingFibration.pushBase (isDiscreteLeftFibration_tupleRange X ι)
      (incidencePullback X ι) (targetRange X W ι)).left
    (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w
        (mappingFibration.pushBase (isDiscreteLeftFibration_tupleRange X ι)
          (incidencePullback X ι) (targetRange X W ι)))).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (tupleRange X ι)))))

/-- **The prestack over the Ran space restricts to those over tuples.** -/
theorem isPullback_spreadRange :
    IsPullback (Prestack.Hom.points (spreadRange X W ι))
      (Prestack.Hom.points (spreadProj X W ι)) (Prestack.Hom.points (ranSpreadProj X W))
      (Prestack.Hom.points (tupleRange X ι)) := by
  refine mappingFibration.isPullback_pushBase _ (incidencePullback X ι) (targetRange X W ι) ?_
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback W.proj (Prestack.ranSpace X).proj)
  change IsPullback (pullback.lift _ _ _ ≫ pullback.fst _ _) _ _
    (Prestack.Hom.points (tupleRange X ι) ≫ (Prestack.ranSpace X).proj)
  rw [pullback.lift_fst, Prestack.Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-- The point of the curve of an incidence over the Ran space. -/
def ranIncidencePoint :
    (Over.map (Prestack.ranSpace X).proj).obj (ranIncidence X) ⟶ (schemeDeRham X).obj :=
  let mark : marks (Prestack.algebraPoints X) PUnit.{u + 1} ⟶ Prestack.algebraPoints X :=
    { app _ := ↾fun y => y PUnit.unit }
  Over.homMk (Prestack.Hom.points ((functorDeRham k).map
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ mark)))
    ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)

/-- The point does not change on taking entries. -/
theorem incidenceRange_ranIncidencePoint :
    incidenceRange X ι ≫ (ranIncidencePoint X).left = (incidencePoint X ι).left := by
  let mark : marks (Prestack.algebraPoints X) PUnit.{u + 1} ⟶ Prestack.algebraPoints X :=
    { app _ := ↾fun y => y PUnit.unit }
  let β := rangeMarked X ι ≫ (markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ mark
  have hβ : incidenceRange X ι ≫ (ranIncidencePoint X).left =
      (elementsToDeRham (incidenceMarks X ι).hom).left ≫
        Prestack.Hom.points ((functorDeRham k).map β) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points ((functorDeRham k).map_comp (rangeMarked X ι) _)).symm)
  have he : lowerElements (incidenceMarks X ι).hom ⋙ CategoryOfElements.map β =
      incidencePointFunctor X ι :=
    elementsFunctor_ext (fun _ => rfl) rfl
  let sq := isPullback_fibreProduct
    (ClassicalPrestack.ofFunctor (Prestack.algebraPoints X)).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  rw [hβ]
  refine sq.hom_ext ?_ ?_
  · refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫
      CartesianMonoidalCategory.fst _ _)
      (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X ι)))).trans
        (CartesianMonoidalCategory.lift_fst _ _)).symm
    rw [← he]
    exact ((Category.assoc _ _ _).trans rfl).trans ((congrArg (· ≫ nerveMap
      (CategoryOfElements.map β)) (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _
        (lowerElements_condition (incidenceMarks X ι).hom))).trans (Category.assoc _ _ _))
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.Hom.points_proj ((functorDeRham k).map β))).trans ?_)).trans
        (Over.w (incidencePoint X ι)).symm
    refine (IsPullback.lift_snd _ _ _ _).trans ?_
    exact (elementsOverMap_fst _ _).symm

/-- Evaluation `Maps(X_dR, W) × Ran X ⟶ W_Ran`. -/
def ranEvaluation : Prestack.prod (localSystems X W) (Prestack.ranSpace X) ⟶ ranSpread X W :=
  ObjectProperty.homMk ((Over.map (Prestack.ranSpace X).proj).map
    (mappingFibration.comap (Prestack.ranSpace X).proj (ranIncidencePoint X) W.obj))

/-- The map `Maps(X_dR, W) × (X^ι)_dR ⟶ Maps(X_dR, W) × Ran X`. -/
def withTuplesRange :
    localSystemsWithTuples X W ι ⟶ Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  ObjectProperty.homMk (Over.homMk (pullback.lift
      (pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points (tupleRange X ι))
      (pullback.condition.trans ((congrArg (_ ≫ ·)
        (Prestack.Hom.points_proj (tupleRange X ι)).symm).trans (Category.assoc _ _ _).symm)))
    ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (tupleRange X ι))))))

/-- It keeps the map out of `X_dR`. -/
theorem withTuplesRange_fst :
    withTuplesRange X W ι ≫ Prestack.prod.fst _ _ = forgetTuple X W ι :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- **Evaluation restricts to restriction to tuples.** -/
theorem restrictToTuple_spreadRange :
    restrictToTuple X W ι ≫ spreadRange X W ι = withTuplesRange X W ι ≫ ranEvaluation X W := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.comap_pushBase (isDiscreteLeftFibration_tupleRange X ι)
      (Prestack.Hom.points_proj (tupleRange X ι)).symm (incidencePullback X ι)
      (ranIncidencePoint X) (incidencePoint X ι) ?_ (targetRange X W ι) rfl))
  rw [← incidenceRange_ranIncidencePoint]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (ranIncidencePoint X).left)
      ((isPullback_incidenceRange X ι).isoPullback_inv_fst))

variable {ι} {κ : Type u} [Finite κ] [Nonempty κ] {φ : ι → κ}

/-- **The maps to the Ran space commute with the diagonals of surjections**, on maps out of
`X_dR`. -/
theorem tupleChange_withTuplesRange (hφ : Function.Surjective φ) :
    tupleChange X W φ ≫ withTuplesRange X W ι = withTuplesRange X W κ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points (tuplesDiagonal_tupleRange X hφ))).trans
        (pullback.lift_snd _ _ _).symm)

/-- **The maps to the Ran space commute with the diagonals of surjections.** -/
theorem spreadDiagonal_spreadRange (hφ : Function.Surjective φ) :
    spreadDiagonal X W φ ≫ spreadRange X W ι = spreadRange X W κ := by
  refine (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.pushBase_comp (isDiscreteLeftFibration_tupleRange X ι)
      (isDiscreteLeftFibration_tuplesDiagonal X φ) (isDiscreteLeftFibration_tupleRange X κ)
      ?_ (incidenceRestrict X φ) (incidencePullback X ι) (incidencePullback X κ) ?_
      (targetRestrict X W φ) (targetRange X W ι) (targetRange X W κ) ?_))).symm
  · exact (congrArg Prestack.Hom.points (tuplesDiagonal_tupleRange X hφ)).symm
  · rw [← cancel_mono (isPullback_incidenceRange X κ).isoPullback.hom]
    refine (Iso.inv_hom_id _).trans (pullback.hom_ext ?_ ?_)
    · rw [Category.id_comp, Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
        incidenceRestrict_incidenceRange X hφ, pullback.lift_fst_assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ ·)
        ((isPullback_incidenceRange X ι).isoPullback_inv_fst)).symm
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.id_comp, Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Over.w (incidenceRestrict X φ))).symm
      exact (pullback.lift_snd _ _ _).symm
  · refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _))).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg _
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).symm
      exact ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (tuplesDiagonal_tupleRange X hφ)).symm).trans (Category.assoc _ _ _).symm)

end LanglandsSpectral

end
