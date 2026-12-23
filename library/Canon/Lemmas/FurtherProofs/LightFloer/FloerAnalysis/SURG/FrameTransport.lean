/-
Lemmas of `FrameTransport`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Winding frames on a diffeomorphic surface

The lemmas of `FloerAnalysis.SURG.FrameTransport` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Surgery.isBand_diffeomorph_comp'`
-/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer Manifold3

open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']

variable [RiemannSurface S] [RiemannSurface S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A band carried along. -/
theorem isBand_diffeomorph_comp' {G : ℝ × ℝ → S} (hG : IsBand G) : IsBand (e ∘ G) where
  contMDiff := e.contMDiff.comp hG.contMDiff
  periodic s t := congrArg e (hG.periodic s t)
  isLocalDiffeomorphAt p hp := (hG.isLocalDiffeomorphAt p hp).comp _ _ (e.isLocalDiffeomorph _)
  injective p q hp hq h := hG.injective p q hp hq (e.injective h)

end FloerAnalysis.Surgery

end
