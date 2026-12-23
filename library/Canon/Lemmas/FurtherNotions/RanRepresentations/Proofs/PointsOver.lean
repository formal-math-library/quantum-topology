import Canon.Lemmas.FurtherNotions.RanRepresentations.SpreadOver
import Canon.Lemmas.FurtherNotions.RanRepresentations.SubsetGraphs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadPoints

/-!
# Spectral points over families of finite subsets

A family of spectral points over dg algebras and a family of points of a prestack over the Ran
space, whose finite subsets have graphs that count there, give dg points of the prestack `W_Ran`
over it.  They are natural in the families and in the prestack.

## Main definitions and results

* `FurtherNotions.pointOver`: the dg points.
* `FurtherNotions.pointOver_comp`, `FurtherNotions.pointOver_map`: they are natural.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement SatakeTheory
open LanglandsSpectral (ranIncidencePoint)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W B B' : Prestack k}
  {K M : SSet.{u + 1}} (t : B ⟶ Prestack.ranSpace X) {t' : B' ⟶ Prestack.ranSpace X}

/-- The graphs of the finite subsets of a family count at a family of spectral points. -/
abbrev SeesOver (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (z : K ⟶ B.points) : Prop :=
  SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) (P ≫ dgPointTuples X W)
    (z ≫ Prestack.Hom.points t)

variable {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
  {z z' : K ⟶ B.points} (h : SeesOver t P z)

/-- The spectral points on the formal neighbourhoods of the finite subsets. -/
def systemOver : K ⟶ (spreadOver X W t).points :=
  pullback.lift (restrictToGraphs h (Over.homMk (U := Over.mk (P ≫ dgPointTuples X W))
    (P ≫ pullback.fst _ _) (Category.assoc _ _ _))).left z (Over.w (restrictToGraphs h _))

variable {t}

include h in
/-- The finite subsets lie over the algebras of the spectral points. -/
theorem SeesOver.proj : z ≫ B.proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  refine (congrArg (z ≫ ·) (Prestack.Hom.points_proj t).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (h.algebras.trans ?_)
  refine Eq.trans ?_ ((congrArg (P ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (P ≫ ·) (Category.assoc _ _ _))

/-- Their algebras. -/
theorem systemOver_proj :
    systemOver t h ≫ (spreadOver X W t).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k :=
  (pullback.lift_snd_assoc _ _ _ _).trans h.proj

/-- **The dg points of the prestack spread over finite subsets** of a family of spectral points. -/
def pointOver : K ⟶ Prestack.dgPoints (spreadOver X W t) :=
  dgPointFamily (systemOver t h) (P ≫ pullback.snd _ _) (systemOver_proj h)

/-- The dg algebras are those of the spectral points. -/
theorem pointOver_algebra :
    pointOver h ≫ Prestack.dgPoints.algebra (spreadOver X W t) = P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- They depend on the families alone. -/
theorem pointOver_congr (hP : P = P') (hz : z = z') (h : SeesOver t P z) (h' : SeesOver t P' z') :
    pointOver h = pointOver h' := by
  subst hP hz
  rfl

include h in
/-- The condition depends on the families alone. -/
theorem SeesOver.congr (hP : P = P') (hz : z = z') : SeesOver t P' z' := by
  subst hP hz
  exact h

include h in
/-- The condition restricts along maps of families. -/
theorem SeesOver.restrict (c : M ⟶ K) : SeesOver t (c ≫ P) (c ≫ z) := by
  rw [SeesOver, Category.assoc, Category.assoc c z]
  exact h.comp c

/-- **They are natural in the family.** -/
theorem pointOver_comp (c : M ⟶ K) (h' : SeesOver t (c ≫ P) (c ≫ z)) :
    pointOver h' = c ≫ pointOver h := by
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (c ≫ ·) (dgPointFamily_points _ _ _))).symm)
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_fst _ _ _))).symm)
      refine Eq.trans ?_ (congrArg CommaMorphism.left (restrictToGraphs_natural h c _))
      exact restrictToGraphs_left_congr (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ _ _
        (Category.assoc _ _ _)
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_snd _ _ _))).symm
  · rw [Category.assoc, pointOver_algebra, pointOver_algebra, Category.assoc]

/-- **They are natural in the prestack over the Ran space.** -/
theorem pointOver_map (f : B ⟶ B') (hf : f ≫ t' = t)
    (h' : SeesOver t' P (z ≫ Prestack.Hom.points f)) :
    pointOver h ≫ Prestack.dgPointsMap (spreadOver.map W f hf) = pointOver h' := by
  have e : systemOver t h ≫ Prestack.Hom.points (spreadOver.map W f hf) = systemOver t' h' := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (spreadOver.map_toRan W f hf))).trans ((pullback.lift_fst _ _ _).trans
          (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))
      exact restrictToGraphs_left_congr rfl ((congrArg (z ≫ ·)
        (congrArg Prestack.Hom.points hf.symm)).trans (Category.assoc _ _ _).symm) _ _ _ _ rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (spreadOver.map_toBase W f hf))).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Prestack.Hom.points f) (pullback.lift_snd _ _ _))
  refine dgPoints_hom_ext ?_ ?_
  · refine Eq.trans ?_ (e.trans (dgPointFamily_points _ _ _).symm)
    refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) (dgPointFamily_map _ _ _ _
      ((congrArg (· ≫ _) e).trans (systemOver_proj h')))).trans ?_
    exact dgPointFamily_points _ _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (pointOver h ≫ ·)
      (Prestack.dgPointsMap_algebra _)).trans ((pointOver_algebra h).trans
        (pointOver_algebra h').symm))

end FurtherNotions

end
