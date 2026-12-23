import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.OverRan
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Points
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.PointsOver
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSpread

/-!
# Points of representations over one operation, over the Ran space

The points of representations over one operation restrict to the formal neighbourhoods of their
tuples.  If these tuples have finite subsets of the curve with the same incidences, the restriction
is that of their spectral points to the graphs of the subsets.

## Main results

* `FurtherNotions.TuplesAt.OverRan.toDgPoints_toSpreadOver`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction SatakeTheory
  LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (operationTarget)
open LanglandsSpectral (ranIncidencePoint)

noncomputable section

namespace FurtherNotions.TuplesAt.OverRan

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ρ : FactorisationOperation.{u + 1}} {T : TuplesAt X ρ} (R : T.OverRan)
  {K : SSet.{u + 1}} {τ : K ⟶ T.tuples.points} {σ : K ⟶ (colourTuples X).left}
  {q : K ⟶ (heckeTuples X).left}

/-- The triples over the finite subsets as triples over the tuples. -/
abbrev overTriples (τ : K ⟶ T.tuples.points) :
    arrowTriples (τ ≫ Prestack.Hom.points R.toRan) (LanglandsSpectral.ranIncidence X).hom ⟶
      arrowTriples τ T.incidence.hom :=
  pushTriples (T := (Prestack.ranSpace X).obj) (T' := T.tuples.obj)
    R.isDiscreteLeftFibration_toRan R.incidencePullback τ

/-- They have the same incidences. -/
private theorem overTriples_end (τ : K ⟶ T.tuples.points) :
    R.overTriples τ ≫ tripleEnd τ T.incidence.hom ≫ R.toRanIncidence = tripleEnd _ _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.toRanIncidence)
    (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      R.isPullback_toRanIncidence.isoPullback_inv_fst).trans (pullback.lift_fst _ _ _))))

/-- Over one operation the triples of points in the graphs of a finite subset are those over the
operation. -/
private theorem triples_keptTriples (hq : σ ≫ colourTuples.toHecke X = q)
    (hr : σ ≫ colourTuples.toOperationTuples X = τ ≫ T.toTuples)
    (h : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) q
      (τ ≫ Prestack.Hom.points R.toRan)) :
    h.triples ≫ keptTriples σ hq hr =
      R.overTriples τ ≫ mappingFibration.alongTriples T.toTuples T.incidenceMap τ _ rfl := by
  let b := R.overTriples τ
  let a := mappingFibration.alongTriples T.toTuples T.incidenceMap τ (τ ≫ T.toTuples) rfl
  have ha₁ : a ≫ triplePoint _ _ = triplePoint _ _ := LanglandsSpectral.alongTriples_point _ _ _ _ _
  have ha₂ : a ≫ tripleArrow _ _ = tripleArrow _ _ ≫ _ :=
    LanglandsSpectral.alongTriples_arrow _ _ _ _ _
  have ha₃ : a ≫ tripleEnd _ _ = tripleEnd τ T.incidence.hom ≫ T.toIncidence :=
    LanglandsSpectral.alongTriples_end _ _ _ _ _
  have hb : b ≫ triplePoint _ _ = triplePoint _ _ := pushTriples_point _ _ _
  have ha : toHomotopy ((b ≫ a) ≫ tripleArrow _ _) =
      (b ▷ Δ[1] ≫ toHomotopy (tripleArrow _ _)) ≫ T.toTuples :=
    (congrArg toHomotopy ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ha₂).trans
      (Category.assoc _ _ _).symm))).trans ((toHomotopy_comp_ihom_map _ _).trans
        (congrArg (· ≫ _) (toHomotopy_comp _ _)))
  have hc {M : SSet.{u + 1}} (b : M ⟶ T.tuples.points) :
      (b ≫ T.toTuples) ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const _ :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) T.toTuples_fst).trans (SSet.comp_const _ _))
  have hp : (h.triples ≫ keptTriples σ hq hr) ≫ triplePoint _ _ = (b ≫ a) ≫ triplePoint _ _ := by
    rw [Category.assoc, keptTriples_point, h.triples_point, Category.assoc, ha₁, hb]
  refine LanglandsSpectral.triples_hom_ext hp (LanglandsSpectral.tupleArrow_ext ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplePoint_comp _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm)))))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (keptTriples_constant σ hq hr h.triples (triplePoint _ _ ≫ q ≫ (heckeTuples X).hom ≫
      fst _ _) ?_).trans (Eq.trans ?_ ((congrArg (· ≫ _) ha).trans (hc _)).symm)
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h.triples_arrow).trans
        ((lift_fst _ _).trans ?_))
      exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)
    · exact (congrArg (fun t => fst _ _ ≫ _ ≫ t) (hc τ)).trans
        ((congrArg (fst _ _ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) ha).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) T.toTuples_toAlgebras).trans ((Category.assoc _ _ _).trans
        (pushTriples_algebras (T := (Prestack.ranSpace X).obj) (T' := T.tuples.obj)
          R.isDiscreteLeftFibration_toRan R.incidencePullback τ
            (Prestack.Hom.points_proj R.toRan)))))).symm
    refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc _ _ _)).trans
      (toHomotopy_comp _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (h.triples ▷ Δ[1] ≫ ·) (keptTriples_algebras σ hq hr)).trans ?_))
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (toHomotopy_comp _ _).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) h.triples_arrow).trans (lift_snd _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (h.triples ≫ ·)
      (keptTriples_end σ hq hr)).trans (h.triples_end.trans ?_))
    have e : (b ≫ a) ≫ tripleEnd _ _ = b ≫ tripleEnd τ T.incidence.hom ≫ T.toIncidence :=
      (Category.assoc _ _ _).trans (congrArg (b ≫ ·) ha₃)
    refine Eq.trans ?_ ((congrArg (· ≫ LanglandsSpectral.incidencePoints X) e).symm.trans
      (Category.assoc _ _ _))
    refine (congrArg (· ≫ _) (R.overTriples_end τ).symm).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Category.assoc _ _ _))).symm
    exact congrArg (fun t => b ≫ tripleEnd τ T.incidence.hom ≫ t) R.toRanIncidence_point

/-- A point over the tuples of the operation, on the triples over its tuple. -/
private theorem adjunctMap_restriction (b : K ⟶ (representationPoints X W).left)
    (hb : b ≫ (representationPoints X W).hom = τ ≫ T.toTuples) :
    mappingFibration.adjunctMap ((Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _) :
        Over.mk τ ⟶ (Over.pullback T.toTuples).obj (representationPoints X W)) ≫
          T.restriction W) ≫ pullback.fst _ _ =
      mappingFibration.alongTriples T.toTuples T.incidenceMap τ _ rfl ≫
        representationValue b hb := by
  let A : Over.mk τ ⟶ (Over.pullback T.toTuples).obj (representationPoints X W) :=
    Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _)
  have e₁ := (congrArg mappingFibration.adjunctMap (Category.assoc A _ _).symm).trans
    (adjunctMap_postcomp (A ≫ mappingFibration.comap T.toTuples T.incidenceMap _) (T.targetMap W))
  have e₂ := mappingFibration.adjunctMap_comap (N := operationIncidence X)
    (W := operationTarget X W) T.toTuples T.incidenceMap A
  have e₃ : (T.targetMap W).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  refine (congrArg (· ≫ pullback.fst _ _) e₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e₃).trans
      ((congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _) e₂).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
    (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
  have e₄ : mappingFibration.overOld (N := operationIncidence X) (W := operationTarget X W)
      T.toTuples A = Over.homMk b hb := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  exact congrArg (fun t => _ ≫ mappingFibration.adjunctMap t ≫ pullback.fst _ _) e₄

/-- **Over one operation the restriction of a point of representations to the neighbourhood of its
tuple** is that of its spectral point to the graphs of the finite subset. -/
theorem restrictToGraphs_toSpectral (b : K ⟶ (representationPoints X W).left)
    (hb : b ≫ (representationPoints X W).hom = τ ≫ T.toTuples)
    (hq : (b ≫ representationPoints.toSpectral X W) ≫ (localSystemPoints X W).hom = q)
    (h : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) q
      (τ ≫ Prestack.Hom.points R.toRan)) :
    restrictToGraphs h (Over.homMk (b ≫ representationPoints.toSpectral X W) hq) =
      (Over.map (Prestack.Hom.points R.toRan)).map
        ((Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _) :
          Over.mk τ ⟶ (Over.pullback T.toTuples).obj (representationPoints X W)) ≫
            T.restriction W) ≫ mappingFibration.pushBase R.isDiscreteLeftFibration_toRan
              R.incidencePullback (R.targetRange W) := by
  let f := b ≫ besidePoints X W
  have hf : f ≫ pullback.snd _ _ = b :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _))
  have hw : f ≫ representationPointsToLocalSystemPoints X W =
      b ≫ representationPoints.toSpectral X W := Category.assoc _ _ _
  have hq' : (f ≫ keptPointTuple X W) ≫ colourTuples.toHecke X = q := by
    rw [Category.assoc, ← representationPointsToLocalSystemPoints_hom, ← Category.assoc, hw, hq]
  have hr : (f ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X = τ ≫ T.toTuples := by
    rw [Category.assoc, keptPointTuple_toOperationTuples, ← Category.assoc, hf, hb]
  let A : Over.mk τ ⟶ (Over.pullback T.toTuples).obj (representationPoints X W) :=
    Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _)
  refine hom_ext_adjunctMap_fst ((adjunctMap_restrictToGraphs h _).trans
    ((congrArg (h.triples ≫ ·) (pointValue_representationPoints _ hq' hr f rfl hq hw hb hf)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ representationValue b hb)
        (R.triples_keptTriples hq' hr h)).trans (Eq.symm ?_)))))
  refine (congrArg (· ≫ pullback.fst _ _) (adjunctMap_pushBase
    R.isDiscreteLeftFibration_toRan R.incidencePullback (R.targetRange W)
      (A ≫ T.restriction W))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (R.overTriples τ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (adjunctMap_restriction b hb)))).trans (Category.assoc _ _ _).symm)

variable (W) in
/-- The spectral points of the points of representations over the operation. -/
abbrev spectralPoints : pointsAt X W ρ ⟶
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.snd _ _ ≫ spectralPoint X W

/-- The points of representations over the operation have the restrictions of their spectral
points. -/
private theorem toSpread_toSpreadOver (h : SeesOver R.toRan (spectralPoints W) (T.tuple W)) :
    T.toSpread W ≫ Prestack.Hom.points (R.toSpreadOver W) = systemOver R.toRan h := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    have hw : spectralPoints W ≫ pullback.fst _ _ =
        toPoints W (ρ := ρ) ≫ representationPoints.toSpectral X W :=
      (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
        (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)
    have hq : spectralPoints W ≫ dgPointTuples X W = (toPoints W (ρ := ρ) ≫
        representationPoints.toSpectral X W) ≫ (localSystemPoints X W).hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (localSystemPoints X W).hom) hw)
    have h' : SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X)
        ((toPoints W (ρ := ρ) ≫ representationPoints.toSpectral X W) ≫ (localSystemPoints X W).hom)
          (T.tuple W ≫ Prestack.Hom.points R.toRan) := by
      rw [← hq]
      exact h
    refine Eq.trans ?_ (restrictToGraphs_left_congr hq rfl h h' _
      (Over.homMk (toPoints W ≫ representationPoints.toSpectral X W) rfl) hw).symm
    exact ((congrArg CommaMorphism.left (R.restrictToGraphs_toSpectral (toPoints W)
      (T.tuple_toTuples W).symm rfl h')).trans rfl).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    refine (Category.assoc _ _ _).trans ((congrArg (T.overTuples W ≫ ·)
      (Over.w (T.restriction W))).trans (pullback.lift_snd _ _ _))

/-- **The points of representations over the operation**, on the neighbourhoods of their tuples, are
their spectral points on the neighbourhoods of the finite subsets. -/
theorem toDgPoints_toSpreadOver (h : SeesOver R.toRan (spectralPoints W) (T.tuple W)) :
    T.toDgPoints W ≫ Prestack.dgPointsMap (R.toSpreadOver W) = pointOver h := by
  have e : T.toDgPoints W = dgPointFamily _ _ (T.toSpread_proj W) :=
    dgPoints_hom_ext ((T.toDgPoints_point W).trans (dgPointFamily_points _ _ _).symm)
      ((T.toDgPoints_algebra W).trans (dgPointFamily_algebra _ _ _).symm)
  have ha : spectralPoints W ≫ pullback.snd _ _ = toDGAlgebra W (ρ := ρ) :=
    (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W))
  refine dgPoints_hom_ext ?_ ?_
  · refine (congrArg (fun f => (f ≫ _) ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e).trans ?_
    refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) (dgPointFamily_map _ _ _ _
      ((congrArg (· ≫ _) (R.toSpread_toSpreadOver h)).trans ((systemOver_proj h).trans
        (congrArg (· ≫ toAnimated k) ha))))).trans ?_
    exact (dgPointFamily_points _ _ _).trans ((R.toSpread_toSpreadOver h).trans
      (dgPointFamily_points _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (T.toDgPoints W ≫ ·)
      (Prestack.dgPointsMap_algebra _)).trans ((T.toDgPoints_algebra W).trans
        (ha.symm.trans (pointOver_algebra h).symm)))

end FurtherNotions.TuplesAt.OverRan

end
