/-
The standard charts of a linked ball.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Lemmas.FloerLinks.Ball.StandardForm
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Standard charts and the standard ball

A linked ball has a standard chart in which its link is `K` exactly when it is the unit ball with
`K` in its boundary `ℝ³ ∪ {∞}`.

## Main results

* `FoamCat.isBallParametrization_of_preserves`: a diffeomorphism from the unit ball that preserves
  orientation is a parametrisation.
* `FoamCat.LinkChart.isStandard_iff_exists_unitBall`: a chart is standard exactly when a
  diffeomorphism from the unit ball that preserves orientation carries the point at infinity, the
  stereographic chart and the link to those of the chart.
-/

open scoped Manifold ContDiff
open Set Function Metric Manifold FoamCat.UnitBall

noncomputable section

namespace FoamCat

/-- A diffeomorphism from the unit ball that preserves orientation is a parametrisation. -/
theorem isBallParametrization_of_preserves {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {o : Orientation (𝓡∂ 4) W}
    (T : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (hT : orientation.Preserves o T)
    {φ : EuclideanSpace ℝ (Fin 4) → W} (hφ : ∀ x ∈ closedBall 0 1, φ x = T (retract x)) :
    IsBallParametrization o φ := by
  refine ⟨(T.contMDiff.comp_contMDiffOn contMDiffOn_retract).congr hφ,
    (T.injective.comp_injOn injOn_retract).congr fun x hx => (hφ x hx).symm, ?_, fun x hx => ?_⟩
  · rw [image_congr hφ]
    show (T ∘ retract) '' closedBall 0 1 = univ
    rw [image_comp, image_retract, image_univ]
    exact EquivLike.range_eq_univ T
  · obtain ⟨b, hb, hbo⟩ := exists_positive_basis (mem_closedBall_zero_iff.1 hx)
    obtain ⟨c, hco, hc⟩ := Orientation.PreservesAt.exists_basis (hT _) rfl b hbo
    rw [mfderivWithin_congr hφ (hφ x hx), hφ x hx]
    refine ⟨c, fun i => ?_, hco⟩
    refine (hc (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i)).symm.trans ?_
    rw [hb i]
    exact (DFunLike.congr_fun (mfderiv_comp_mfderivWithin x
      ((T.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiffOn_retract x hx).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (by simp [interior_closedBall]) x hx)))
      (EuclideanSpace.single i (1 : ℝ))).symm

/-- **Standard charts**: the chart `c` of `X` is standard under `φ` exactly when `φ` is a
diffeomorphism from the unit ball that preserves orientation, carries the point at infinity of
`ℝ³ ∪ {∞}` and the stereographic chart to those of `c`, and the link of `c` to the link of `X`. -/
theorem LinkChart.isStandard_iff_exists_unitBall {X : BallLink} (c : LinkChart X)
    (φ : EuclideanSpace ℝ (Fin 4) → X.space) :
    c.IsStandard φ ↔ ∃ T : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space, orientation.Preserves X.orientation T ∧
      (∀ x ∈ closedBall 0 1, φ x = T (retract x)) ∧
      T (retract (EuclideanSpace.single 3 1)) = c.point ∧ (∀ x, T (chart x) = c.toFun x) ∧
      ∀ i t, T (UnitBall.link c.link i t) = X.link i t := by
  constructor
  · intro h
    exact ⟨FloerLinks.Ball.paramDiffeo h.1, FloerLinks.Ball.preserves_paramDiffeo h.1,
      fun x hx => (FloerLinks.Ball.paramDiffeo_retract h.1 (mem_closedBall_zero_iff.1 hx)).symm,
      (FloerLinks.Ball.paramDiffeo_retract h.1 (by simp)).trans h.2.1.symm,
      fun x => (FloerLinks.Ball.paramDiffeo_apply h.1 _).trans (h.2.2 x).symm,
      fun i t => FloerLinks.Ball.paramDiffeo_link h i t⟩
  · rintro ⟨T, hT, hφ, hp, hc, -⟩
    refine ⟨isBallParametrization_of_preserves T hT hφ, ?_, fun x => ?_⟩
    · rw [hφ _ (by simp), hp]
    · rw [hφ _ (sphere_subset_closedBall (Knot.stereoInv x).2), retract_stereoInv, hc]

end FoamCat
