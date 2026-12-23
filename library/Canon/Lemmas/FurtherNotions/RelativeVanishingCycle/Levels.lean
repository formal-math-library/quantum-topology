import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Implicit

/-!
# Regular levels

The tangent vectors of a level of a function at a point where its derivative is onto are the
velocities of the curves in the level, and the vectors that the derivative kills.

## Main results

* `FurtherNotions.VanishingCycle.exists_curve`
* `FurtherNotions.VanishingCycle.mem_tangent_iff`
-/

open Function Set Filter Topology EmbeddedKahler

namespace FurtherNotions.VanishingCycle

/-- A vector killed by the derivative of a function at a regular point is the velocity of a curve
in the level. -/
theorem exists_curve {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G : E → W} {G' : E →L[ℝ] W}
    {y v : E} (hG : HasStrictFDerivAt G G' y) (hs : Surjective G') (hv : G' v = 0) :
    ∃ c : ℝ → E, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ᶠ r in 𝓝 0, G (c r) = G y := by
  have hr : G'.range = ⊤ := LinearMap.range_eq_top.2 hs
  let w : G'.ker := ⟨v, hv⟩
  have h1 : HasDerivAt (fun r : ℝ => r • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  refine ⟨fun r => hG.implicitFunction G G' hr (G y) (r • w), ?_, ?_, ?_⟩
  · simp
  · exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hG.to_implicitFunction hr).hasFDerivAt h1
      (zero_smul ℝ w).symm
  · have h2 : Tendsto (fun r : ℝ => r • w) (𝓝 0) (𝓝 0) := by simpa using h1.continuousAt.tendsto
    exact (tendsto_const_nhds.prodMk_nhds h2).eventually (hG.map_implicitFunction_eq hr)

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {G : E → W} {G' : E →L[ℝ] W} {Y : Set E} {y v : E}

/-- The derivative of a map that is constant on a set near a point vanishes on the tangent
space. -/
theorem apply_eq_zero_of_mem_tangent (hG : HasFDerivAt G G' y)
    (hY : ∀ᶠ z in 𝓝[Y] y, G z = G y) (hv : v ∈ tangent Y y) : G' v = 0 := by
  have h : tangentConeAt ℝ Y y ⊆ (G'.ker : Submodule ℝ E) := fun w hw => by
    have h1 : HasFDerivWithinAt G (0 : E →L[ℝ] W) Y y :=
      (hasFDerivWithinAt_const (G y) y Y).congr_of_eventuallyEq hY rfl
    exact hG.hasFDerivWithinAt.unique_on h1 hw
  exact Submodule.span_le.2 h hv

/-- The tangent space of a regular level is the kernel of the derivative. -/
theorem mem_tangent_iff [CompleteSpace E] [FiniteDimensional ℝ W] (hG : HasStrictFDerivAt G G' y)
    (hs : Surjective G') (hY : ∀ᶠ z in 𝓝 y, z ∈ Y ↔ G z = G y) : v ∈ tangent Y y ↔ G' v = 0 := by
  refine ⟨fun hv => apply_eq_zero_of_mem_tangent hG.hasFDerivAt
    (eventually_nhdsWithin_iff.2 (hY.mono fun z hz => hz.1)) hv, fun hv => ?_⟩
  refine Submodule.subset_span ?_
  obtain ⟨c, hc0, hc, hcG⟩ := exists_curve hG hs hv
  have hcY : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ Y := by
    have h2 : Tendsto c (𝓝 0) (𝓝 y) := hc0 ▸ hc.continuousAt.tendsto
    filter_upwards [hcG, h2.eventually hY] with r h1 h2
    exact h2.2 h1
  have h1 := (hc.hasFDerivAt.hasFDerivWithinAt (s := {r | c r ∈ Y})).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ {r | c r ∈ Y} 0 by
      rw [tangentConeAt_of_mem_nhds hcY]
      trivial)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, hc0] at h1
  exact tangentConeAt_mono (image_subset_iff.2 fun s hs => hs) h1

end FurtherNotions.VanishingCycle
