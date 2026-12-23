/-
The normalised disc maps of the proofs and the official conformal maps of the closed disc.
-/
import Canon.Lemmas.Links2.UnitDisc.Conformal
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMapFamily
import Canon.Published2.RiemannMap

/-!
# The normalised disc maps of the proofs and the official conformal maps of the closed disc

Let `e` be an embedding of the closed unit disc in the plane.  The normalised Riemann map of `e` in
the proofs is the conformal map of the closed disc onto the image of `e` that takes the centre to
`0` and `1` to `e 1`.

## Main results

* `Published2.Links.RiemannMap.isNormalisedDiscMap_iff`: the two notions agree.
-/

open Metric Set

namespace Published2.Links.RiemannMap

/-- **Normalised disc maps agree**: for an embedding `e` of the closed disc, `F` is the normalised
Riemann map of `e` exactly if it is the conformal map of the closed disc onto the image of `e` with
`F 0 = 0` and `F 1 = e 1`. -/
theorem isNormalisedDiscMap_iff {e F : ℂ → ℂ} (hc : ContinuousOn e (closedBall 0 1))
    (hi : InjOn e (closedBall 0 1)) : Canon.IsNormalisedDiscMap e F ↔
      Published2.RiemannMap.IsClosedDiscMap (e '' closedBall 0 1) 0 (e 1) F := by
  constructor
  · intro h
    refine ⟨h.continuousOn, ?_, UnitDisc.isConformalTransformation_iff.2
      ⟨isOpen_ball, h.differentiableOn, h.injOn.mono ball_subset_closedBall⟩, h.apply_zero,
      h.apply_one⟩
    have hF : F '' closedBall 0 1 = e '' closedBall 0 1 := by
      rw [← ball_union_sphere, image_union, image_union, h.image_ball, h.image_sphere]
    exact hF ▸ h.injOn.bijOn_image
  · intro h
    have hF := h.bijOn.injOn
    have him := h.bijOn.image_eq
    have hball : F '' ball 0 1 = e '' ball 0 1 :=
      (Canon.subset_image_unitBall_of_isOpen hc hi (Canon.isOpen_image_unitBall h.continuousOn hF)
        (him ▸ image_mono ball_subset_closedBall)).antisymm
      (Canon.subset_image_unitBall_of_isOpen h.continuousOn hF (Canon.isOpen_image_unitBall hc hi)
        (him.symm ▸ image_mono ball_subset_closedBall))
    have hsphere : sphere (0 : ℂ) 1 = closedBall 0 1 \ ball 0 1 := closedBall_sdiff_ball.symm
    obtain ⟨-, g, hg, hgF, -⟩ := UnitDisc.exists_inverse h.conformal
    refine ⟨h.continuousOn, fun z hz => (h.conformal.2.2 z hz).2.differentiableWithinAt, hF,
      h.map_zero, h.map_one, hball, ?_, g, hball ▸ hg, hgF, ?_⟩
    · rw [hsphere, hF.image_sdiff_subset ball_subset_closedBall,
        hi.image_sdiff_subset ball_subset_closedBall, him, hball]
    · rw [← hball]
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg F (hgF hz)

end Published2.Links.RiemannMap
