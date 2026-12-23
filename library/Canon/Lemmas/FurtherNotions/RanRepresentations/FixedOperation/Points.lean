import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RetractDescent

/-!
# Points of representations over one operation

The points of representations over one operation, with their dg algebras, are tuples of this
operation with a map to `W` out of all the arrows out of the tuple, also those that change the
operation.  Restriction to the arrows that keep the operation is a deformation retraction onto the
dg points of the prestack of such tuples with a map from their formal neighbourhood to `W`.

## Main definitions and results

* `FurtherNotions.pointsAt X W ρ`: the points over an operation.
* `FurtherNotions.TuplesAt.toDgPoints`: their map to the dg points of the prestack.
* `FurtherNotions.TuplesAt.descends_toDgPoints`: sections descend along it.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ρ : FactorisationOperation.{u + 1})

/-- The points of representations over one operation, with their dg algebras. -/
abbrev pointsAt : SSet.{u + 1} :=
  LanglandsSpectral.operationPoints
    (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) ρ

namespace TuplesAt

variable {X ρ} (T : TuplesAt X ρ)

/-- Such a point as a point of the spaces over the operations. -/
abbrev toPoints : pointsAt X W ρ ⟶ (representationPoints X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- Its dg algebra. -/
abbrev toDGAlgebra : pointsAt X W ρ ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The dg algebra presents the algebra. -/
theorem toPoints_toAlgebras :
    toPoints W (ρ := ρ) ≫ representationPoints.toAlgebras X W = toDGAlgebra W ≫ toAnimated k :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.condition
    (f := representationPoints.toAlgebras X W) (g := toAnimated k))).trans
      (Category.assoc _ _ _).symm)

/-- Its tuple lies over the operation. -/
theorem toPoints_hom :
    (toPoints W (ρ := ρ) ≫ (representationPoints X W).hom) ≫ (operationTuples X).hom =
      (toDGAlgebra W ≫ toAnimated k) ≫ atOperation ρ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((SSet.comp_const _ _).symm.trans
      ((congrArg (_ ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm))
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _))))
  · refine Eq.trans ?_ ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm))
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (toPoints_toAlgebras W))

/-- The tuple of points of the curve of such a point. -/
def tuple : pointsAt X W ρ ⟶ T.tuples.points :=
  T.isPullback_toTuples.lift (toPoints W ≫ (representationPoints X W).hom)
    (toDGAlgebra W ≫ toAnimated k) (toPoints_hom W)

/-- It is the tuple of the point. -/
theorem tuple_toTuples :
    T.tuple W ≫ T.toTuples = toPoints W ≫ (representationPoints X W).hom :=
  T.isPullback_toTuples.lift_fst _ _ _

/-- It lies over the algebra of the point. -/
theorem tuple_proj : T.tuple W ≫ T.tuples.proj = toDGAlgebra W ≫ toAnimated k :=
  T.isPullback_toTuples.lift_snd _ _ _

/-- Such a point over the tuples of the operation. -/
def overTuples : pointsAt X W ρ ⟶ pullback (representationPoints X W).hom T.toTuples :=
  pullback.lift (toPoints W) (T.tuple W) (T.tuple_toTuples W).symm

/-- Such a point as a point of the prestack of tuples with a map from their neighbourhood. -/
def toSpread : pointsAt X W ρ ⟶ (T.spread W).points :=
  T.overTuples W ≫ (T.restriction W).left

/-- It keeps the algebra. -/
theorem toSpread_proj : T.toSpread W ≫ (T.spread W).proj = toDGAlgebra W ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (T.overTuples W ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T.tuples.proj) (Over.w (T.restriction W))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
    (T.tuple_proj W))

/-- **The points over the tuples of the operation with their dg algebras are those over the
operation.** -/
theorem isPullback_overTuples :
    IsPullback (T.overTuples W) (toDGAlgebra W)
      (pullback.snd (representationPoints X W).hom T.toTuples ≫ T.tuples.proj)
      (toAnimated k) := by
  refine IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (T.tuple_proj W))
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
    · have h := h₁ =≫ pullback.fst _ _
      rw [Category.assoc, Category.assoc, overTuples, pullback.lift_fst] at h
      exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  · have hp : a ≫ pullback.fst _ _ ≫ (representationPoints X W).hom =
        a ≫ pullback.snd _ _ ≫ T.toTuples :=
      congrArg (a ≫ ·) pullback.condition
    have ha : (a ≫ pullback.fst _ _) ≫ representationPoints.toAlgebras X W = b ≫ toAnimated k := by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ w)
      refine (congrArg (a ≫ ·) (Category.assoc _ _ _).symm).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _))).trans ?_
      exact congrArg (fun t => a ≫ pullback.snd _ _ ≫ t) T.toTuples_toAlgebras
    have ho : pullback.lift (a ≫ pullback.fst _ _) b ha ≫ pullback.fst _ _ ≫
        representationPoints.toOperation X W = SSet.const (nerveEquiv.symm ρ) := by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _).symm)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _))).trans ?_
      refine (congrArg (fun t => a ≫ pullback.snd _ _ ≫ t) T.toTuples_fst).trans ?_
      exact (congrArg (a ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
    let z : C ⟶ pointsAt X W ρ := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from C) _
      ((SSet.comp_const _ _).trans ho.symm)
    have hz : z ≫ pullback.snd _ _ = pullback.lift (a ≫ pullback.fst _ _) b ha :=
      pullback.lift_snd _ _ _
    have hz₁ : z ≫ toPoints W = a ≫ pullback.fst _ _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (pullback.lift_fst _ _ _))
    have hz₂ : z ≫ toDGAlgebra W = b :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (pullback.lift_snd _ _ _))
    refine ⟨z, pullback.hom_ext ?_ (T.isPullback_toTuples.hom_ext ?_ ?_), hz₂⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans hz₁)
    · refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (pullback.lift_snd _ _ _)).trans (T.tuple_toTuples W)))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₁).trans
        ((Category.assoc _ _ _).trans (hp.trans (Category.assoc _ _ _).symm)))
    · refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (T.tuple_proj W)))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans
        (w.symm.trans (Category.assoc _ _ _).symm))

/-- Such a point as a dg point of the prestack. -/
def toDgPoints : pointsAt X W ρ ⟶ (Prestack.dgPoints (T.spread W) : SSet.{u + 1}) :=
  (Prestack.isPullback_dgPoints _).lift (T.toSpread W) (toDGAlgebra W) (T.toSpread_proj W)

/-- It keeps the point. -/
theorem toDgPoints_point :
    T.toDgPoints W ≫ (Prestack.dgPoints (T.spread W)).ι ≫ fst _ _ = T.toSpread W :=
  (Prestack.isPullback_dgPoints _).lift_fst _ _ _

/-- It keeps the dg algebra. -/
theorem toDgPoints_algebra :
    T.toDgPoints W ≫ Prestack.dgPoints.algebra (T.spread W) = toDGAlgebra W :=
  (Prestack.isPullback_dgPoints _).lift_snd _ _ _

/-- **Sections descend along the map to the dg points of the prestack.** -/
theorem descends_toDgPoints {S Y : SSet.{u + 1}} [Quasicategory S] {q : Y ⟶ S}
    (hq : InnerFibration q) (w : DGAlgebra k ⟶ S) :
    MarkedPair.Descends q (Prestack.dgPoints.algebra (T.spread W) ≫ w) (T.toDgPoints W) := by
  refine SatakeTheory.descends_of_isPullback hq (T.isPullback_overTuples W)
    (Prestack.isPullback_dgPoints _) (r := (T.restriction W).left) (s := (T.extension W).left) ?_
    (congrArg CommaMorphism.left (T.extension_restriction W))
    (lift (snd _ _) (fst _ _) ≫ (T.homotopy W).left) ?_ ?_ ?_
    (T.toDgPoints_point W) (T.toDgPoints_algebra W) w
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T.tuples.proj) (Over.w (T.extension W)))
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (snd _ _) (fst _ _) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.tuples.proj)
        (Over.w (T.homotopy W))).trans (Category.assoc _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans (T.homotopy_start W))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans (T.homotopy_end W))

end TuplesAt

end FurtherNotions

end
