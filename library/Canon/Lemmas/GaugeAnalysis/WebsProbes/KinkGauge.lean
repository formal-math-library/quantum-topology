/-
A rotation of frames with a kink is no isomorphism of bifold bundles.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# A kinked change of frames

The rotation by the angle `|x₀|` is continuous but has no derivative on the plane `x₀ = 0`, so it
is no isomorphism of the trivial bundle with itself, and no isomorphism of marked connections.
-/

noncomputable section

namespace GaugeAnalysis.WebsProbes

open Set InstantonWeb InstantonWeb.FlatModel
open scoped ContDiff

/-- The rotation by the angle `|x₀|` about the first axis. -/
def kinkRotation : FrameZeroForm (smoothAtlas 3) :=
  fun _ x => rotation |x 0|

/-- It is continuous. -/
theorem continuous_kinkRotation : Continuous (kinkRotation ()) := by
  have hr : Continuous rotation :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotation t).continuousAt
  exact hr.comp (PiLp.continuous_apply 2 _ 0).abs

/-- It is no isomorphism of the trivial bundle with itself. -/
theorem not_isBundleIso_kinkRotation : ¬ trivialBundle.IsBundleIso trivialBundle kinkRotation := by
  intro h
  have hd : DifferentiableAt ℝ (kinkRotation ()) 0 :=
    ((h.1 ()).differentiableOn (by simp)).differentiableAt Filter.univ_mem
  let l : ℝ → Coord 3 := fun t => t • EuclideanSpace.single 0 1
  have hl : DifferentiableAt ℝ l 0 := differentiableAt_id.smul_const _
  have hl0 : l 0 = 0 := zero_smul ℝ _
  have he : DifferentiableAt ℝ
      (fun t => (kinkRotation () (l t) (EuclideanSpace.single 1 1)) 2) 0 := by
    have := (DifferentiableAt.comp (f := l) (g := kinkRotation ()) 0 (by rw [hl0]; exact hd) hl :
      DifferentiableAt ℝ (fun t => kinkRotation () (l t)) 0)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp 0
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 1 1)).differentiableAt.comp 0 this)
  have hg : (fun t => (kinkRotation () (l t) (EuclideanSpace.single 1 1)) 2) =
      fun t : ℝ => Real.sin |t| := funext fun t => by
    simp [kinkRotation, l, rotation, ofMatrix_apply]
  rw [hg] at he
  have h1 : HasDerivWithinAt (fun t : ℝ => Real.sin |t|) 1 (Ici 0) 0 := by
    refine HasDerivWithinAt.congr ?_ (fun t ht => by rw [abs_of_nonneg ht]) (by simp)
    simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => Real.sin |t|) (-1) (Iic 0) 0 := by
    refine HasDerivWithinAt.congr (f := fun t : ℝ => -Real.sin t) ?_
      (fun t ht => by rw [abs_of_nonpos ht, Real.sin_neg]) (by simp)
    exact (Real.hasDerivAt_sin 0).neg.hasDerivWithinAt.congr_deriv (by simp)
  have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 he.hasDerivAt.hasDerivWithinAt
  have e2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h2 he.hasDerivAt.hasDerivWithinAt
  linarith

/-- So it relates no marked connections on the trivial bundle. -/
theorem not_isIso_kinkRotation {c c' : MarkedConnection (smoothAtlas 3) univ ∅}
    (hc : c.bundle = trivialBundle) (hc' : c'.bundle = trivialBundle) :
    ¬ c.IsIso c' kinkRotation :=
  fun h => not_isBundleIso_kinkRotation (by simpa [hc, hc'] using h.1)

end GaugeAnalysis.WebsProbes

end
