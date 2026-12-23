import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistValue

/-!
# The bundles of a twisted point at the marked points

The twist keeps the marked points and acts on the bundle at each of them by the value of the local
system at that point, in every degree: on automorphisms as on bundles.

## Main results

* `LanglandsTheory.markedPoint_twist` and `LanglandsTheory.markedValue_twist`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) {n : ℕ}

/-- A pair of simplices is the simplex of the pair. -/
theorem lift_app_eq {T A B C : SSet.{u + 1}} {f : A ⟶ C} {g : B ⟶ C} (a : T ⟶ A) (b : T ⟶ B)
    (h : a ≫ f = b ≫ g) {d : SimplexCategoryᵒᵖ} (p : T.obj d)
    {u' : SSet.stdSimplex.obj d.unop ⟶ A} {v : SSet.stdSimplex.obj d.unop ⟶ B}
    (w : u' ≫ f = v ≫ g) (hu : u' = SSet.yonedaEquiv.symm (a.app d p))
    (hv : v = SSet.yonedaEquiv.symm (b.app d p)) :
    SSet.yonedaEquiv (pullback.lift u' v w) = (pullback.lift a b h).app d p := by
  subst hu hv
  refine (Equiv.eq_symm_apply _).1 (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, pullback.lift_fst]
  · rw [pullback.lift_snd, SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, pullback.lift_snd]

/-- Evaluation after the twist is evaluation, acted on by the value of the local system. -/
theorem eval_representationTwist
    (h : ((mappingFibration.eval (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _) ≫
          W.proj =
      (pullback.snd _ _ ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) ≫ V.proj) :
    pullback.lift (pullback.fst _ _ ≫ (representationTwist X m τ).left) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (representationTwist X m τ))).trans
          pullback.condition)) ≫
      (mappingFibration.eval (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _ =
      pullback.lift ((mappingFibration.eval (operationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _)
        (pullback.snd _ _ ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) h ≫ m.left := by
  ext d p
  let x := mappingFibration.pairLeft p
  let z := mappingFibration.pairRight p
  let q := (pullback.lift (f := (representationPoints X W).hom) (g := (operationIncidence X).hom)
    (pullback.fst _ _ ≫ (representationTwist X m τ).left) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (representationTwist X m τ))).trans
          pullback.condition))).app d p
  have hl : mappingFibration.pairLeft q = (representationTwist X m τ).left.app d x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (pullback.fst (representationPoints X W).hom (operationIncidence X).hom ≫
        (representationTwist X m τ).left) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (representationTwist X m τ))).trans
        pullback.condition))) d) p :)
  have hr : mappingFibration.pairRight q = z :=
    congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
        (pullback.fst (representationPoints X W).hom (operationIncidence X).hom ≫
          (representationTwist X m τ).left) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (representationTwist X m τ))).trans
          pullback.condition))) d) p :)
  obtain ⟨h', e⟩ := evalSimplex_representationTwist X m τ x z (mappingFibration.pairRight_hom p)
  refine ((congrArg (fun y => (pullback.fst W.proj (operationTuples.toAlgebras X)).app d y)
    (mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom q)
      (h' := (mappingFibration.pairRight_hom p).trans (show x.base = _ from rfl)) hl hr)).trans
      e).trans ?_
  exact congrArg (fun y => m.left.app d y) (lift_app_eq _ _ h p h'
    (congrArg SSet.yonedaEquiv.symm rfl) (SSet.yonedaEquiv_symm_comp _ _))

variable (n)
  (ha : (representationTwist X m τ).left ≫ representationPoints.toAlgebras X W =
    representationPoints.toAlgebras X W)
  (hω : dgPointsOverMap (representationTwist X m τ).left ha ≫
      pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W =
    pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W)

/-- The map of the points over the one-colour tuple that the twist gives. -/
abbrev twistPoints : wholePartPoints X W n ⟶ wholePartPoints X W n :=
  partPoints.map (dgPointsOverMap (a := representationPoints.toAlgebras X W)
    (a' := representationPoints.toAlgebras X W) (representationTwist X m τ).left ha) hω
    (wholeVertex n)

/-- It twists the point of the spaces. -/
theorem twistPoints_point :
    twistPoints X m τ n ha hω ≫ wholePartPoints.point X W n =
      wholePartPoints.point X W n ≫ (representationTwist X m τ).left := by
  simp only [twistPoints, partPoints.map, dgPointsOverMap, Category.assoc]
  rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_fst]

/-- The marked points stay. -/
theorem markedPoint_twist (i : Fin (n + 1)) :
    twistPoints X m τ n ha hω ≫ pointMark X W n i = pointMark X W n i := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  have hb : twistPoints X m τ n ha hω ≫ wholePartPoints.base X W n =
      wholePartPoints.base X W n := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [twistPoints, partPoints.map, Category.assoc, lift_fst, pullback.lift_fst]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      refine Eq.trans ?_ (lift_snd _ _).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (twistPoints_point X m τ n ha hω)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ha)))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (hb.trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (twistPoints_point X m τ n ha hω)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Over.w (representationTwist X m τ)))))))

/-- **At each marked point a twisted point has its bundle acted on by the value of the local
system there**, in every degree. -/
theorem markedValue_twist (i : Fin (n + 1))
    (h : markedValue X W n i ≫ W.proj =
      (pointMark X W n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) ≫ V.proj) :
    twistPoints X m τ n ha hω ≫ markedValue X W n i =
      pullback.lift (markedValue X W n i)
        (pointMark X W n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) h ≫ m.left := by
  have hE : ((mappingFibration.eval (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _) ≫
          W.proj =
      (pullback.snd _ _ ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) ≫ V.proj := by
    simp only [Category.assoc, pullback.condition, Prestack.Hom.points_proj,
      operationIncidencePoint_proj]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ operationTuples.toAlgebras X) (Over.w (mappingFibration.eval
        (operationIncidence X) ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)))).trans
          (Category.assoc _ _ _))
  let L := pullback.lift (f := (representationPoints X W).hom) (g := (operationIncidence X).hom)
    (wholePartPoints.point X W n) (pointMark X W n i) (pointMark_hom X W n i).symm
  have e : twistPoints X m τ n ha hω ≫ L = L ≫ pullback.lift
      (pullback.fst _ _ ≫ (representationTwist X m τ).left) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (representationTwist X m τ))).trans
          pullback.condition)) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [L, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact twistPoints_point X m τ n ha hω
    · simp only [L, Category.assoc, pullback.lift_snd]
      exact markedPoint_twist X m τ n ha hω i
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (eval_representationTwist X m τ hE)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) ?_)))))
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm

end LanglandsTheory

end
