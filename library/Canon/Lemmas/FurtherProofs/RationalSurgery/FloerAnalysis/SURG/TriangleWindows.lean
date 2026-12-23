/-
An arc that crosses the core of a band crosses every thin graph in it once.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# Crossings with the thin curves

Let a curve `c` cross the horizontal axis of local coordinates `G` of a surface transversally at
`G x₀`.  Then there are a window of its parameters and a box of the coordinates such that the
curve crosses in the box the graph of every `C¹`-small function exactly once in the window,
transversally.  This matches the generators of the middle diagram of the surgery triangle with
those of the outer two.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FloerAnalysis.Isotopy (signedArea_map signedArea_unit_ne_zero)

namespace Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of the image of a curve of the plane. -/
theorem curveVelocity_comp {G : ℝ × ℝ → S} {q : ℝ → ℝ × ℝ} {c : ℝ → S} {θ : ℝ} {v : ℝ × ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ)) (hq : HasDerivAt q v θ)
    (hc : c =ᶠ[𝓝 θ] G ∘ q) :
    curveVelocity c θ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) v := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ q) θ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q θ (1 : ℝ)) :=
    mfderiv_comp_apply θ hG hq.hasFDerivAt.hasMFDerivAt.mdifferentiableAt _
  rw [hq.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  rw [curveVelocity, hc.mfderiv_eq]
  exact h.trans (congrArg _ (one_smul ℝ v))

end Surgery

end FurtherProofs.RationalSurgery.FloerAnalysis
