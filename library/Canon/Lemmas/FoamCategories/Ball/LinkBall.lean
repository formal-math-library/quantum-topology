/-
The unit ball with a link in its boundary and the radial annuli over it.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lemmas.FoamCategories.Ball.RadialAnnuli

/-!
# The unit ball with a link

## Main definitions

* `FoamCat.BallLink.unitBall K`: the unit ball with the link `K` in its boundary.
* `FoamCat.BallCobordism.radialSurface K`: the radial annuli as an oriented surface.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The unit ball with a link of `ℝ³` put in its boundary sphere. -/
abbrev BallLink.unitBall : BallLink where
  space := UnitBall.Pt
  orientation := UnitBall.orientation
  exists_parametrization' := ⟨UnitBall.retract, UnitBall.contMDiffOn_retract,
    UnitBall.injOn_retract, UnitBall.image_retract, fun _ hx =>
      UnitBall.exists_positive_basis (mem_closedBall_zero_iff.1 hx)⟩
  numComponents := n
  link := UnitBall.link K
  link_subset_boundary' := UnitBall.link_subset_boundary K

/-- The retraction parametrises the unit ball positively. -/
theorem UnitBall.isBallParametrization_pt :
    IsBallParametrization UnitBall.orientation UnitBall.retract :=
  ⟨UnitBall.contMDiffOn_retract, UnitBall.injOn_retract, UnitBall.image_retract, fun _ hx =>
    UnitBall.exists_positive_basis (mem_closedBall_zero_iff.1 hx)⟩

/-- The antipodal map of `ℝ⁴` preserves the orientation, so followed by the retraction it
parametrises the unit ball positively as well. -/
theorem UnitBall.isBallParametrization_antipodal :
    IsBallParametrization UnitBall.orientation fun x => UnitBall.retract (-x) := by
  have hB : MapsTo (fun x : EuclideanSpace ℝ (Fin 4) => -x) (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by simpa using hx
  have hn : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => -x := contDiff_id.neg
  refine ⟨UnitBall.contMDiffOn_retract.comp hn.contMDiff.contMDiffOn hB,
    fun x hx y hy h => neg_injective (UnitBall.injOn_retract (hB hx) (hB hy) h), ?_,
    fun x hx => ?_⟩
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, hx, rfl⟩ := UnitBall.image_retract.ge (mem_univ q)
    exact ⟨-x, hB hx, congrArg UnitBall.retract (neg_neg x)⟩
  · obtain ⟨b, hb, hbo⟩ := UnitBall.exists_positive_basis (x := -x) (by simpa using hx)
    refine ⟨b.unitsSMul fun _ => -1, fun i => ?_, hbo ▸ ?_⟩
    · have hu : UniqueMDiffWithinAt (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
          (by simp [interior_closedBall]) x hx)
      have hd : HasMFDerivWithinAt (𝓡 4) (𝓡 4) (fun y : EuclideanSpace ℝ (Fin 4) => -y)
          (closedBall 0 1) x (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) :=
        ((hasFDerivAt_id x).neg).hasFDerivWithinAt.hasMFDerivWithinAt
      have e := (((UnitBall.contMDiffOn_retract (-x) (hB hx)).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt.comp x hd hB).mfderivWithin hu
      refine Eq.trans ?_ (congrArg (fun D => D (EuclideanSpace.single i (1 : ℝ))) e).symm
      rw [Basis.unitsSMul_apply, hb i]
      simp only [Units.smul_def, Units.val_neg, Units.val_one]
      exact (neg_one_smul ℝ _).trans (map_neg _ _).symm
    · refine ((b.orientation_eq_iff_det_pos _).2 ?_).symm
      rw [show (⇑(b.unitsSMul fun _ => (-1 : ℝˣ))) = fun i => (-1 : ℝ) • b i from
        funext fun i => by simp [Basis.unitsSMul_apply], AlternatingMap.map_smul_univ,
        Basis.det_self]
      norm_num

namespace BallCobordism

open UnitBall in
/-- The radial annuli over a link as an oriented surface. -/
def radialSurface : OrientedSurface (𝓡∂ 4) Pt where
  carrier := range (annuliMap K)
  boundary := annuliMap K '' (𝓡∂ 2).boundary (Manifold.Sheets (Fin n) RoundAnnulus.Pt)
  frames := annuliFrames K
  exists_parametrization' := ⟨_, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, RoundAnnulus.orientation, annuliMap K,
    contMDiff_annuliMap K, injective_annuliMap K, injective_mfderiv_annuliMap K, rfl, rfl, rfl⟩

end BallCobordism

end FoamCat

end
