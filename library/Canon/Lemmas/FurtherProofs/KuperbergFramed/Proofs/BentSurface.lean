/-
A surface in a three-manifold and its bend in a chart.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals

/-!
# Bent surfaces

The bend of a surface attaches a handle to each of its two sides. The surface and its bend are given
by functions on the manifold, and a chart shows them as the two surfaces of the model.

## Main definitions

* `IsBentSurface h h' ψ`: the surface `h' = 0` is the bend of the surface `h = 0` in the chart `ψ`.
-/

open Metric
open Canon.BirthModel (flat height)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The surface `h' = 0` is the bend of the surface `h = 0` in the chart `ψ`. The image of the chart
contains the ball of radius `128`, and off the ball of radius `64` nothing has changed. -/
structure IsBentSurface (h h' : M → ℝ)
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0
  contMDiff_bent : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h'
  regular_bent : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0
  mem_maximalAtlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  sign_eq : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 128,
    SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y)
  sign_bent : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 128,
    SignType.sign (h' (ψ.symm y)) = SignType.sign (height 1 (-1) 0 y)
  sign_out : ∀ p ∉ ψ.symm '' closedBall 0 64, SignType.sign (h' p) = SignType.sign (h p)

end FurtherProofs.KuperbergFramed
