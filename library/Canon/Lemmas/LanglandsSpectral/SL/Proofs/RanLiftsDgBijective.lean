import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LiftsAlongDgPoints
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanLiftsBijective

/-!
# Isomorphisms near all finite subsets on dg points

For every left fibration over the dg points of pairs of maps out of `X_dR`, restriction of lifts
to the paths along the constant paths is bijective on homotopy classes, provided the target has
affine paths and pullback along the incidence to the curve is bijective on sections of affine
left fibrations (Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.3).

## Main results

* `LanglandsSpectral.bijective_mapπ₀_liftsAlong_ranConstantPaths`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits Simplicial
open InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The product of a map with the identity is its base change along the projection. -/
theorem isPullback_prodMap {A B : Prestack k} (m : A ⟶ B) (R : Prestack k) :
    IsPullback (Prestack.Hom.points (Prestack.prod.fst A R))
      (Prestack.Hom.points (Prestack.prod.map m (𝟙 R))) (Prestack.Hom.points m)
      (Prestack.Hom.points (Prestack.prod.fst B R)) := by
  have h₁ : Prestack.Hom.points (Prestack.prod.map m (𝟙 R)) ≫ pullback.snd B.proj R.proj =
      pullback.snd A.proj R.proj :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine IsPullback.of_bot (h₁₁ := Prestack.Hom.points (Prestack.prod.fst A R))
    (v₂₁ := pullback.snd B.proj R.proj) (v₂₂ := B.proj) (h₃₁ := R.proj) ?_
    (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback B.proj R.proj)
  rw [h₁, Prestack.Hom.points_proj m]
  exact IsPullback.of_hasPullback A.proj R.proj

variable [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Isomorphisms near all finite subsets on dg points.** -/
theorem bijective_mapπ₀_liftsAlong_ranConstantPaths
    (ha : IsAffineMorphism (Prestack.Hom.points (pathsEnds W)))
    (hK : ∀ (T : Prestack k) {E : SSet.{u + 1}}
      (q : E ⟶ (Prestack.prod T (schemeDeRham X)).points),
      SSet.leftFibrations q → IsAffineMorphism q → Function.Bijective (SSet.mapπ₀
        (mapOver.precomp (Prestack.Hom.points (incidenceTimes X T)) (Category.comp_id _) q)))
    (sqD : IsPullback
      (Prestack.dgPointsMap (Prestack.prod.fst (systemsPaths X W) (Prestack.ranSpace X)))
      (Prestack.dgPointsMap
        (Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (Prestack.ranSpace X))))
      (Prestack.dgPointsMap (pathsEnds (localSystems X W)))
      (Prestack.dgPointsMap (Prestack.prod.fst
        (Prestack.prod (localSystems X W) (localSystems X W)) (Prestack.ranSpace X))))
    (hcD : Prestack.dgPointsMap (ranConstantPaths X W) ≫
        Prestack.dgPointsMap (ranPathsEnds X W) =
      Prestack.dgPointsMap
        (Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (Prestack.ranSpace X))))
    {A : SSet.{u + 1}}
    (z : A ⟶ (Prestack.dgPoints (Prestack.prod (localSystems X W) (localSystems X W)) :
      SSet.{u + 1}))
    (hz : SSet.leftFibrations z) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong sqD
      (Prestack.dgPointsMap (ranConstantPaths X W)) hcD
      (z' := pullback.snd z (Prestack.dgPointsMap (Prestack.prod.fst
        (Prestack.prod (localSystems X W) (localSystems X W)) (Prestack.ranSpace X))))
      (g := pullback.fst z _) pullback.condition.symm)) := by
  refine bijective_mapπ₀_liftsAlong_dgPointsMap
    (pathFibreProduct.leftFibrations_pairs _ _ (localSystems X W).property)
    (leftFibrations_ranPathsEnds X W) (isPullback_prodMap _ _)
    (congrArg Prestack.Hom.points (ranConstantPaths_ends X W)) (fun {T} τ _ ↦ ?_) sqD hcD z hz
  refine ⟨_, timesRan τ, Prestack.prod.fst T _, isPullback_prodMap τ _, ?_⟩
  convert bijective_mapπ₀_ranPathsOfLifts τ ha (hK T) using 2
  refine mapOver.hom_ext _ _ ?_
  rw [liftsAlong, mapOver.whiskerLeft_curry_ev, ranPathsOfLifts, mapOver.whiskerLeft_curry_ev]
  have sq := isPullback_prodMap (pathsEnds (localSystems X W)) (Prestack.ranSpace X)
  refine congrArg (· ≫ _) (sq.hom_ext ?_ ?_)
  · exact (sq.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (sq.lift_snd _ _ _).trans (pullback.hom_ext ?_ ?_)
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))).symm
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
        (whiskerRight_fst_assoc _ _ _))).symm
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _)))).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans
            (pullback.lift_snd _ _ _))).symm

end LanglandsSpectral

end
