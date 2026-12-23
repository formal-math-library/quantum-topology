import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# The values at the marked points of restricted local systems

A map `g : X_dR ⟶ W` restricts to the formal neighbourhood of each tuple.  The bundle at the
marked point with the label `i` of this restriction is the value of `g` at the point with the
label `i`.  Where two labels have the same point every point of the spaces has the same bundle.

## Main definitions and results

* `LanglandsTheory.RepresentationObject.neighbourhoodRestriction`: the restriction, over all tuples.
* `LanglandsTheory.RepresentationObject.markedValue_neighbourhoodRestriction`: its values at the
  marked points.
* `LanglandsTheory.RepresentationObject.markedValue_congr`: equal marked points have equal bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.RepresentationObject

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The restriction of a map from `X_dR` to the neighbourhood over a simplex of tuples. -/
def restrictionMap (g : schemeDeRham X ⟶ W) {K : SSet.{u + 1}}
    (b : K ⟶ (operationTuples X).left) :
    (arrowsOut (operationIncidence X)).obj (Over.mk b) ⟶
      (Over.pullback (operationTuples.toAlgebras X)).obj W.obj :=
  Over.homMk (pullback.lift
    (pullback.snd _ _ ≫ operationIncidencePoint X ≫ Prestack.Hom.points g)
    (pullback.snd _ _ ≫ (operationIncidence X).hom)
    (by
      simp only [Category.assoc]
      exact congrArg (_ ≫ ·) ((congrArg (operationIncidencePoint X ≫ ·)
        (Prestack.Hom.points_proj g)).trans (operationIncidencePoint_proj X))))
    (pullback.lift_snd _ _ _)

/-- Restrictions are compatible. -/
theorem map_restrictionMap (g : schemeDeRham X ⟶ W) {K K' : SSet.{u + 1}}
    {b : K ⟶ (operationTuples X).left} {b' : K' ⟶ (operationTuples X).left}
    (f : Over.mk b' ⟶ Over.mk b) :
    (arrowsOut (operationIncidence X)).map f ≫ restrictionMap g b = restrictionMap g b' := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
      pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_snd_assoc]
  · exact (Over.w _).trans (Over.w _).symm

/-- A map `g : X_dR ⟶ W` as a point of the spaces over every tuple: its restriction to the
formal neighbourhood of the tuple. -/
def neighbourhoodRestriction (g : schemeDeRham X ⟶ W) :
    (operationTuples X).left ⟶ (representationPoints X W).left where
  app d := ↾fun σ => MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
    (restrictionMap g (SSet.yonedaEquiv.symm σ))
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun σ => by
    refine MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective ?_) ?_
    · refine (Equiv.apply_symm_apply _ _).trans ?_
      exact (congrArg ((operationTuples X).left.map θ) (Equiv.apply_symm_apply _ σ).symm).trans
        (SSet.yonedaEquiv_naturality θ.unop _)
    · exact ((congrArg _ (map_restrictionMap g _)).trans (map_restrictionMap g _)).symm

/-- The restriction lies over its tuple. -/
theorem neighbourhoodRestriction_hom (g : schemeDeRham X ⟶ W) :
    neighbourhoodRestriction g ≫ (representationPoints X W).hom = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Equiv.apply_symm_apply _ _)

/-- Evaluated at an incidence, the restriction of `g` is the value of `g` at its point. -/
theorem eval_neighbourhoodRestriction (g : schemeDeRham X ⟶ W) {K : SSet.{u + 1}}
    (t : K ⟶ (operationTuples X).left) (z : K ⟶ (operationIncidence X).left)
    (h : (t ≫ neighbourhoodRestriction g) ≫ (representationPoints X W).hom =
      z ≫ (operationIncidence X).hom) :
    pullback.lift (t ≫ neighbourhoodRestriction g) z h ≫
        (mappingFibration.eval (operationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _ =
      z ≫ operationIncidencePoint X ≫ Prestack.Hom.points g := by
  ext d x
  let p := (pullback.lift (t ≫ neighbourhoodRestriction g) z h).app d x
  have hl : mappingFibration.pairLeft p = (neighbourhoodRestriction g).app d (t.app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (t ≫ neighbourhoodRestriction g) z h) d) x
  have hr : mappingFibration.pairRight p = SSet.yonedaEquiv.symm (z.app d x) :=
    congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (t ≫ neighbourhoodRestriction g) z h) d) x)
  have hz : SSet.yonedaEquiv.symm (z.app d x) ≫ (operationIncidence X).hom =
      MappingSimplex.base ((neighbourhoodRestriction g).app d (t.app d x)) :=
    (congrArg (· ≫ (operationIncidence X).hom) hr.symm).trans
      ((mappingFibration.pairRight_hom p).trans (congrArg MappingSimplex.base hl))
  refine (congrArg (fun y => (pullback.fst W.proj (operationTuples.toAlgebras X)).app d y)
    (mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom p) (h' := hz)
      hl hr)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_)
    ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm (z.app d x))
      (operationIncidencePoint X ≫ Prestack.Hom.points g)).trans
        (congrArg (fun y => (operationIncidencePoint X ≫ Prestack.Hom.points g).app d y)
          (Equiv.apply_symm_apply _ _)))
  simp only [Category.assoc]
  change _ ≫ _ ≫ (restrictionMap g _).left ≫ _ = _
  simp only [restrictionMap, Over.homMk_left]
  erw [pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd_assoc]

section MarkedValue

variable {n : ℕ}

/-- On the restriction of `g : X_dR ⟶ W` the bundle at the marked point with the label `i` is the
value of `g` at the marked point with the label `i`, naturally in the points. -/
theorem markedValue_neighbourhoodRestriction (g : schemeDeRham X ⟶ W) {K : SSet.{u + 1}}
    (p : K ⟶ wholePartPoints X W n) (t : K ⟶ (operationTuples X).left)
    (h : p ≫ wholePartPoints.point X W n = t ≫ neighbourhoodRestriction g) (i : Fin (n + 1)) :
    p ≫ markedValue X W n i =
      p ≫ pointMark X W n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points g := by
  have h' : (t ≫ neighbourhoodRestriction g) ≫ (representationPoints X W).hom =
      (p ≫ pointMark X W n i) ≫ (operationIncidence X).hom :=
    (congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) (pointMark_hom X W n i).symm).trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ ((eval_neighbourhoodRestriction g t (p ≫ pointMark X W n i) h').trans
    (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact h
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- Labels with the same marked point have the same bundle, whatever the map on the
neighbourhood: only over distinct points can the bundles be any family. -/
theorem markedValue_congr {K : SSet.{u + 1}} (p : K ⟶ wholePartPoints X W n) (i j : Fin (n + 1))
    (h : p ≫ pointMark X W n i = p ≫ pointMark X W n j) :
    p ≫ markedValue X W n i = p ≫ markedValue X W n j := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact h

end MarkedValue

end LanglandsTheory.RepresentationObject

end
