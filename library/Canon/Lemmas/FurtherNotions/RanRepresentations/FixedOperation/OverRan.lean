import Canon.Lemmas.LanglandsTheory.ModuleLabels.Triples
import Canon.Lemmas.LanglandsSpectral.HK.Family.IncidenceLifts
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Equivalence
import Canon.Lemmas.FurtherNotions.RanRepresentations.SpreadOver

/-!
# Tuples over one operation, over the Ran space

Tuples over one operation may have finite subsets of the curve, whose incidences are those of the
tuples.  Then the prestack of tuples with a map from their formal neighbourhood to a prestack `W` is
the prestack `W_Ran`, restricted to the tuples.

## Main definitions and results

* `FurtherNotions.TuplesAt.OverRan`: the finite subsets.
* `FurtherNotions.TuplesAt.OverRan.toSpreadOver`: the map to `W_Ran` over the tuples, with
  `FurtherNotions.TuplesAt.OverRan.isIso_toSpreadOver`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory.ModuleLabels

noncomputable section

namespace FurtherNotions.TuplesAt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{u + 1}}

/-- Finite subsets of the curve for tuples over one operation, with the same incidences. -/
structure OverRan (T : TuplesAt X ρ) where
  /-- The finite subsets. -/
  toRan : T.tuples ⟶ Prestack.ranSpace X
  /-- The incidences as incidences with the finite subsets. -/
  toRanIncidence : T.incidence.left ⟶ (ranIncidence X).left
  isPullback_toRanIncidence : IsPullback toRanIncidence T.incidence.hom (ranIncidence X).hom
    (Prestack.Hom.points toRan)
  toRanIncidence_point : toRanIncidence ≫ (ranIncidencePoint X).left ≫ curvePoints X =
    T.toIncidence ≫ incidencePoints X

namespace OverRan

variable {T : TuplesAt X ρ} (R : T.OverRan) (W : Prestack k)

/-- The finite subsets have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_toRan :
    IsDiscreteLeftFibration (Prestack.Hom.points R.toRan) := by
  refine (Prestack.isDiscreteLeftFibration_functorDeRham
    (finiteSubsets (Prestack.algebraPoints X))).of_comp ?_
  exact (congrArg IsDiscreteLeftFibration (Prestack.Hom.points_proj R.toRan)).mpr
    T.isDiscreteLeftFibration_proj

/-- The incidences of the finite subsets, pulled back to the tuples. -/
def incidencePullback :
    (Over.pullback (Prestack.Hom.points R.toRan)).obj (ranIncidence X) ⟶ T.incidence :=
  Over.homMk R.isPullback_toRanIncidence.isoPullback.inv (IsPullback.isoPullback_inv_snd _)

instance : IsIso R.incidencePullback :=
  have : IsIso ((Over.forget _).map R.incidencePullback) :=
    inferInstanceAs (IsIso R.isPullback_toRanIncidence.isoPullback.inv)
  isIso_of_reflects_iso _ (Over.forget _)

/-- The target over the tuples to that over the Ran space. -/
def targetRange :
    (Over.map (Prestack.Hom.points R.toRan)).obj (T.target W) ⟶ targetOverRan X W :=
  Over.homMk (pullback.lift (pullback.fst W.proj T.tuples.proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points R.toRan)
      (by rw [Category.assoc, Prestack.Hom.points_proj]; exact pullback.condition))
    (pullback.lift_snd _ _ _)

/-- The map to the prestack over the Ran space. -/
def toRanSpread : T.spread W ⟶ ranSpread X W :=
  ObjectProperty.homMk (Over.homMk
    (mappingFibration.pushBase R.isDiscreteLeftFibration_toRan R.incidencePullback
      (R.targetRange W)).left
    (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w
        (mappingFibration.pushBase R.isDiscreteLeftFibration_toRan R.incidencePullback
          (R.targetRange W)))).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Prestack.Hom.points_proj R.toRan))))

/-- The tuple of a point. -/
def spreadProj : T.spread W ⟶ T.tuples :=
  ObjectProperty.homMk (Over.homMk (mappingFibration _ _).hom rfl)

/-- The prestack over the Ran space restricts to the one over the tuples. -/
theorem isPullback_toRanSpread :
    IsPullback (Prestack.Hom.points (R.toRanSpread W)) (Prestack.Hom.points (spreadProj W))
      (Prestack.Hom.points (ranSpreadProj X W)) (Prestack.Hom.points R.toRan) := by
  refine mappingFibration.isPullback_pushBase _ R.incidencePullback (R.targetRange W) ?_
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback W.proj (Prestack.ranSpace X).proj)
  change IsPullback (pullback.lift _ _ _ ≫ pullback.fst _ _) _ _
    (Prestack.Hom.points R.toRan ≫ (Prestack.ranSpace X).proj)
  rw [pullback.lift_fst, Prestack.Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-- **The map to the prestack `W_Ran` over the tuples.** -/
def toSpreadOver : T.spread W ⟶ spreadOver X W R.toRan :=
  spreadOver.lift (R.toRanSpread W) (spreadProj W)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (R.isPullback_toRanSpread W).w))

/-- **It is an isomorphism.** -/
theorem isIso_toSpreadOver : IsIso (R.toSpreadOver W) := by
  have : IsIso (Prestack.Hom.points (R.toSpreadOver W)) :=
    inferInstanceAs (IsIso (R.isPullback_toRanSpread W).isoPullback.hom)
  have : IsIso ((Over.forget _).map ((ObjectProperty.ι _).map (R.toSpreadOver W))) := this
  have : IsIso ((ObjectProperty.ι _).map (R.toSpreadOver W)) :=
    isIso_of_reflects_iso _ (Over.forget _)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

end OverRan

end FurtherNotions.TuplesAt

end
