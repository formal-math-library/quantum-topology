/-
Functions on embedded discs of three-manifolds with a nonzero derivative along the disc.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Derivatives along an embedded disc

Let a function vanish at a point of a smoothly embedded closed disc of a three-manifold.  Its
derivative along the disc is zero there exactly when, on the disc, it is of smaller order than the
distance from the point in coordinates of the manifold.  So the derivative being nonzero depends on
the disc as a subset alone.

## Main results

* `Published2.Links.Manifold3.isLittleO_disc_iff`
-/

open Set Metric Filter Function Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- An injective continuous map of a compact set carries its neighbourhoods to those of the
image. -/
theorem map_nhdsWithin_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) {x : X}
    (hx : x ∈ K) : map f (𝓝[K] x) = 𝓝[f '' K] (f x) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 := (hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding.map_nhds_eq ⟨x, hx⟩
  rw [range_domRestrict] at h1
  rw [nhdsWithin_eq_map_subtype_coe hx, map_map]
  exact h1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]

/-- **The derivative along a disc.**  At a point of an embedded closed disc where a function
vanishes, its derivative along the disc is zero exactly when on the disc the function is of smaller
order than the distance in coordinates. -/
theorem isLittleO_disc_iff {f : ℂ → N} {F : N → ℝ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
    (hfz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) f z)
    (hd : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) (hF : DifferentiableAt ℝ (F ∘ f) z)
    (h0 : F (f z) = 0) :
    (F =o[𝓝[f '' closedBall 0 1] (f z)]
      fun y => extChartAt (𝓡 3) (f z) y - extChartAt (𝓡 3) (f z) (f z)) ↔
    fderiv ℝ (F ∘ f) z = 0 := by
  set K := closedBall (0 : ℂ) 1
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z
  have hA : Injective A := hd
  have hp : HasFDerivAt (extChartAt (𝓡 3) (f z) ∘ f) A z := by
    have h := hfz.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have hθ := hp.hasFDerivWithinAt (s := K) |>.isTheta_sub
    (LinearMap.isClosedEmbedding_of_injective (f := A.toLinearMap)
      (LinearMap.ker_eq_bot.2 hA)).isEmbedding.isInducing
  have huniq : UniqueDiffWithinAt ℝ K z := uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) z hz
  rw [← map_nhdsWithin_of_injOn (isCompact_closedBall _ _) hf hi hz, isLittleO_map]
  have h1 : ((F ∘ f) =o[𝓝[K] z] fun w => w - z) ↔ HasFDerivWithinAt (F ∘ f) (0 : ℂ →L[ℝ] ℝ) K z := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    simp only [comp_apply, h0, sub_zero, zero_apply]
    rfl
  refine (hθ.isLittleO_congr_right).trans (h1.trans ⟨fun h => ?_, fun h => ?_⟩)
  · exact huniq.eq hF.hasFDerivAt.hasFDerivWithinAt h
  · exact h ▸ hF.hasFDerivAt.hasFDerivWithinAt

end Published2.Links.Manifold3
