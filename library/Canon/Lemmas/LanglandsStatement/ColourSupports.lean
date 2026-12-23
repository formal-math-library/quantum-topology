import Canon.LanglandsStatement.LocalSystemPoints.KeptTuples
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportLifts
import Canon.Lemmas.LanglandsSpectral.HK.Family.IncidenceLifts

/-!
# Supports over colours are incidences

Over an operation of Hecke actions whose output is a colour of the factorisation operad, the points
of the curve that count are the incidences of the operation of that operad.

## Main definitions and results

* `LanglandsStatement.heckeSupportToColourSupport`,
  `LanglandsStatement.colourSupportToOperationIncidence`: the supports over tuples at colours, as
  supports at colours and as incidences.
* `LanglandsStatement.existsUnique_incidence`: there is exactly one map of supports to incidences
  over the tuples of the factorisation operad that keeps the points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The incidences over a colour, from the supports. -/
def colourSupportToOperationIncidence :
    (Over.map (colourTuples.toOperationTuples X)).obj (colourSupport X) ⟶ operationIncidence X :=
  Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ colourBaseToFactorisation)
      (pullback.snd _ _ ≫ nerveMap (colourSupportToIncidence X))
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) reducedColourChains_toFactorisation.symm).trans
          ((pullback.condition_assoc _).trans (Category.assoc _ _ _).symm))))
    (by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
        refine (pullback.lift_fst _ _ _).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
        exact (pullback.lift_fst_assoc _ _ _ _).symm
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
        refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
        rfl)

/-- The pairs over colours that count are those of all pairs that count, over colours. -/
theorem isPullback_colourSupport :
    IsPullback
      (nerveMap ((heckeSupportProperty X).lift ((colourSupportProperty X).ι ⋙
        Functor.Elements.precomp (colourToHecke (k := k)) (heckePairFunctor X))
          fun e => e.property))
      (nerveMap ((colourSupportProperty X).ι ⋙
        CategoryOfElements.π ((colourToHecke (k := k)) ⋙ heckePairFunctor X)))
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))
      (nerveMap (colourToHecke (k := k))) :=
  (isPullback_nerveMap_lift_inverseImage (Functor.Elements.precomp (colourToHecke (k := k)) _)
    (heckeSupportProperty X)).paste_vert
      (isPullback_nerveMap_elements_precomp (colourToHecke (k := k)) (heckePairFunctor X))

/-- A support over a tuple at a colour is a support at colours. -/
def heckeSupportToColourSupport :
    (Over.pullback (colourTuples.toHecke X)).obj (heckeSupport X) ⟶ colourSupport X :=
  let z := pullback.fst (heckeSupport X).hom (colourTuples.toHecke X)
  let e := pullback.snd (heckeSupport X).hom (colourTuples.toHecke X)
  let c := e ≫ (colourTuples X).hom
  have eH : colourTuples.toHecke X ≫ (heckeTuples X).hom =
      (colourTuples X).hom ≫ colourBaseToHecke := pullback.lift_fst _ _ _
  have eS : (heckeSupport X).hom ≫ (heckeTuples X).hom = pullback.fst (reducedHeckeChains (k := k))
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X))) :=
    pullback.lift_fst _ _ _
  have hc : c ≫ colourBaseToHecke = z ≫ pullback.fst _ _ :=
    (Category.assoc e _ _).trans
      ((congrArg (e ≫ ·) eH.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (heckeTuples X).hom) pullback.condition.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) eS)))))
  have hz : (z ≫ pullback.snd _ _) ≫
      nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)) =
        (c ≫ reducedColourChains) ≫ nerveMap colourToHecke := by
    refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·)
      reducedColourChains_toHecke.symm).trans (Category.assoc _ _ _).symm)
  Over.homMk
    (pullback.lift c ((isPullback_colourSupport X).lift (z ≫ pullback.snd _ _)
      (c ≫ reducedColourChains) hz) ((isPullback_colourSupport X).lift_snd _ _ _).symm)
    (by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        refine (isPullback_nerveMap_elements_precomp (colourToHecke (k := k))
          (heckeTupleFunctor X)).hom_ext ?_ ?_
        · refine (Category.assoc _ _ _).trans ?_
          refine Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ _) pullback.condition).trans
            ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (pullback.lift_snd _ _ _)).trans
              (Category.assoc _ _ _).symm)))
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))).symm
          refine Eq.trans ?_ (Category.assoc _ _ _)
          exact ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ nerveMap ((heckeSupportProperty X).ι ⋙
              NatTrans.mapElements (heckePairTuple X)))
              ((isPullback_colourSupport X).lift_fst _ _ hz)))
        · refine (Category.assoc _ _ _).trans ?_
          refine ((isPullback_colourSupport X).lift_snd _ _ hz).trans ?_
          refine (Category.assoc _ _ _).trans ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          exact congrArg (e ≫ ·) pullback.condition)

/-- The points of the curve of supports over colours. -/
def colourSupportPoints : (colourSupport X).left ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  pullback.snd _ _ ≫ nerveMap ((colourSupportProperty X).ι ⋙
    Functor.Elements.precomp colourToHecke (heckePairFunctor X) ⋙
      LanglandsTheory.SpectralFibration.pairPointFunctor X)

/-- The incidence of a support over a colour has the same point of the curve. -/
theorem colourSupportToOperationIncidence_points :
    (colourSupportToOperationIncidence X).left ≫ LanglandsSpectral.incidencePoints X =
      colourSupportPoints X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullback.lift_snd _ _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- A support over a tuple at a colour keeps its point of the curve. -/
theorem heckeSupportToColourSupport_points :
    (heckeSupportToColourSupport X).left ≫ colourSupportPoints X =
      pullback.fst _ _ ≫ LanglandsTheory.SpectralFibration.supportPoints X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
  have key := fun {M : SSet.{u + 1}} (a : M ⟶ _) b e ↦
    congrArg (· ≫ nerveMap ((heckeSupportProperty X).ι ⋙
      LanglandsTheory.SpectralFibration.pairPointFunctor X))
      ((isPullback_colourSupport X).lift_fst a b e)
  exact (Category.assoc _ _ _).symm.trans ((key _ _ _).trans (Category.assoc _ _ _))

/-- Supports over tuples of the factorisation operad, as incidences. -/
def keptSupportToIncidence : (Over.map (pullback.snd _ _)).obj
    ((Over.pullback (keptTuples.toHecke X)).obj (heckeSupport X)) ⟶ operationIncidence X :=
  Over.homMk
    (pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ (colourTuples.isPullback_toOperationTuples X).isoPullback.inv)
        (pullback.condition.trans (Category.assoc _ _ _).symm) ≫
      (heckeSupportToColourSupport X).left ≫ (colourSupportToOperationIncidence X).left)
    (by
      have h₁ : (heckeSupportToColourSupport X).left ≫ (colourSupport X).hom = pullback.snd _ _ :=
        Over.w _
      have h₂ : (colourSupportToOperationIncidence X).left ≫ (operationIncidence X).hom =
          (colourSupport X).hom ≫ colourTuples.toOperationTuples X := Over.w _
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) h₁))))).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (_ ≫ ·) (IsPullback.isoPullback_inv_snd _))

/-- They have the same points. -/
theorem keptSupportToIncidence_points :
    (keptSupportToIncidence X).left ≫ LanglandsSpectral.incidencePoints X =
      pullback.fst _ _ ≫ LanglandsTheory.SpectralFibration.supportPoints X := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (colourSupportToOperationIncidence_points X)).trans
      (heckeSupportToColourSupport_points X)))).trans ?_)
  exact pullback.lift_fst_assoc _ _ _ _

/-- **Over the tuples of the factorisation operad, exactly one map of supports to incidences keeps
the points.** -/
theorem existsUnique_incidence :
    ∃! g : (Over.map (pullback.snd _ _)).obj ((Over.pullback (keptTuples.toHecke X)).obj
        (heckeSupport X)) ⟶ operationIncidence X,
      g.left ≫ pullback.snd _ _ ≫
          nerveMap ((operationIncidenceProperty X).ι ⋙ LanglandsSpectral.pairPointFunctor X) =
        pullback.fst _ _ ≫ pullback.snd _ _ ≫ nerveMap
          ((heckeSupportProperty X).ι ⋙ LanglandsTheory.SpectralFibration.pairPointFunctor X) :=
  ⟨keptSupportToIncidence X, keptSupportToIncidence_points X, fun g hg => Over.OverMorphism.ext
    (LanglandsSpectral.incidence_hom_ext ((Over.w g).trans (Over.w _).symm)
      (hg.trans (keptSupportToIncidence_points X).symm))⟩

end LanglandsStatement

end
