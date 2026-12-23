import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread

/-!
# Fibres of evaluation over the Ran space

The map `W_{X^I} ⟶ W_Ran` is a left fibration, along it evaluation on `Maps(X_dR, W) × Ran` is
restriction to tuples strictly, and every map to `W_Ran` from a prestack with a strongly initial
point factors through one of them.  So affineness of the fibres of the restrictions to tuples
gives that of the fibres of evaluation over the Ran space.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isPullback_restrictToTuple_spreadRange`: the strict square.
* `LanglandsSpectral.exists_comp_spreadRange`: lifts of affine points.
* `LanglandsSpectral.isAffineMorphism_points_fibreToProd_ranEvaluation`: the fibres.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section Lifts

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ι : Type u) [Finite ι] [Nonempty ι]

/-- Every point of the Ran space is the set of entries of a tuple. -/
theorem exists_tupleRange_app (x : (Prestack.ranSpace X).points _⦋0⦌) :
    ∃ (I : SurjectionIndex.{u}) (t : (tuplesDeRham X (ULift.down I).carrier).points _⦋0⦌),
      (Prestack.Hom.points (tupleRange X (ULift.down I).carrier)).app _ t = x := by
  obtain ⟨⟨n, A⟩, hA⟩ := x
  obtain ⟨e, rfl⟩ : ∃ e, nerveEquiv.symm e = n := ⟨nerveEquiv n, nerveEquiv.symm_apply_apply n⟩
  let T := e.2.1
  have : Finite T := e.2.2.1
  have : Nonempty T := e.2.2.2.to_subtype
  refine ⟨AsSmall.up.obj ⟨T⟩, ?_⟩
  let y : ((functorDeRham k).obj (marks (Prestack.algebraPoints X) T)).points _⦋0⦌ :=
    ⟨(nerveEquiv.symm ⟨e.1, fun i => i.1⟩, A), ?_⟩
  · have := isIso_elementsToDeRham (tupleMarks X T).hom
    refine ⟨(inv (elementsToDeRham (tupleMarks X T).hom).left).app _ y, ?_⟩
    have h : (elementsToDeRham (tupleMarks X T).hom).left.app _
        ((inv (elementsToDeRham (tupleMarks X T).hom).left).app _ y) = y := by
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl
    refine (congrArg ((Prestack.Hom.points ((functorDeRham k).map (rangeMarks X T))).app _) h).trans
      (Subtype.ext (Prod.ext ?_ rfl))
    refine ComposableArrows.ext₀ ?_
    exact congrArg (Sigma.mk e.1) (Subtype.ext Subtype.range_coe)
  · exact hA

/-- The map `W_{X^ι} ⟶ W_Ran` is a left fibration. -/
theorem leftFibrations_spreadRange :
    SSet.leftFibrations (Prestack.Hom.points (spreadRange X W ι)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_spreadRange X W ι).flip (isDiscreteLeftFibration_tupleRange X ι).leftFibrations

/-- **Restriction to tuples is the strict base change of evaluation.** -/
theorem isPullback_restrictToTuple_spreadRange :
    IsPullback (Prestack.Hom.points (restrictToTuple X W ι))
      (Prestack.Hom.points (withTuplesRange X W ι)) (Prestack.Hom.points (spreadRange X W ι))
      (Prestack.Hom.points (ranEvaluation X W)) := by
  refine (IsPullback.of_bot ?_ (congrArg
    (fun m : localSystemsWithTuples X W ι ⟶ ranSpread X W => Prestack.Hom.points m)
    (restrictToTuple_spreadRange X W ι)).symm (isPullback_spreadRange X W ι)).flip
  have e₁ : Prestack.Hom.points (restrictToTuple X W ι) ≫ Prestack.Hom.points (spreadProj X W ι) =
      pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj :=
    Over.w (mappingFibration.comap _ _ _)
  have e₂ : Prestack.Hom.points (ranEvaluation X W) ≫ Prestack.Hom.points (ranSpreadProj X W) =
      pullback.snd (localSystems X W).proj (Prestack.ranSpace X).proj :=
    Over.w (mappingFibration.comap _ _ _)
  rw [e₁, e₂]
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have e₃ : Prestack.Hom.points (withTuplesRange X W ι) ≫
      pullback.fst (localSystems X W).proj (Prestack.ranSpace X).proj =
        pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj :=
    pullback.lift_fst _ _ _
  rw [e₃, Prestack.Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-- **Affine points of `W_Ran` lift to some `W_{X^I}`.** -/
theorem exists_comp_spreadRange {U : Prestack k} {x : U.points _⦋0⦌} (hx : IsStronglyInitial x)
    (u : U ⟶ ranSpread X W) :
    ∃ (I : SurjectionIndex.{u}) (u₁ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      u₁ ≫ spreadRange X W (ULift.down I).carrier = u := by
  obtain ⟨I, t, ht⟩ := exists_tupleRange_app X
    ((Prestack.Hom.points (ranSpreadProj X W)).app _ ((Prestack.Hom.points u).app _ x))
  obtain ⟨y, hy, -⟩ := ((Types.isPullback_iff _ _ _ _).1
    ((isPullback_spreadRange X W (ULift.down I).carrier).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 _ t ht.symm
  obtain ⟨g, hg, -⟩ := (leftFibrations_spreadRange X W
    (ULift.down I).carrier).exists_map_of_isStronglyInitial (Prestack.Hom.points u) hx y hy
  exact ⟨I, ObjectProperty.homMk (Over.homMk g (by
    rw [← Over.w (spreadRange X W (ULift.down I).carrier).hom, ← Category.assoc]
    exact (congrArg (· ≫ _) hg).trans (Over.w u.hom))),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hg)⟩

end Lifts

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Affine fibres of the restrictions to tuples give affine fibres of evaluation.** -/
theorem isAffineMorphism_points_fibreToProd_ranEvaluation
    (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj
          (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
            (restrictToTuple X W (ULift.down I).carrier)))))
    (U : Prestack k) (u : U ⟶ ranSpread X W)
    (hU : ∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) :
    IsAffineMorphism (Prestack.Hom.points
      (fibreToProd (Prestack.prod.fst _ _) u (ranEvaluation X W))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨x, hx⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (Prestack.isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) U)).1 hU
  obtain ⟨I, u₁, rfl⟩ := exists_comp_spreadRange X W hx u
  refine isAffineMorphism_points_fibreToProd_of_isPullback _ _ _
    (leftFibrations_spreadRange X W _) (restrictToTuple X W _)
    (withTuplesRange X W (ULift.down I).carrier) (isPullback_restrictToTuple_spreadRange X W _)
    u₁ ?_
  rw [withTuplesRange_fst]
  exact (isAffineMorphism_pathReplacement_iff _).1 (haff I U u₁ hU)

end LanglandsSpectral

end
