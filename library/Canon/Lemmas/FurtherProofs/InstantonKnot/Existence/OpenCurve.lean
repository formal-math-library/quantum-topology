/-
The speeds of curves in an open subset of a manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftFrame

/-!
# Curves in an open subset

The components of the velocities of a curve in an open subset of a three-manifold are the same in
the open subset and in the manifold.

* `FurtherProofs.InstantonKnot.frameSpeed_openFrame`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace InstantonFloer.Closed FarTopology.InstantonClosed

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {U : Opens M}

/-- The speeds of a curve in an open subset are those in the manifold. -/
theorem frameSpeed_openFrame {c : ℝ → U} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (τ : ℝ) :
    frameSpeed e (fun r => (c r : M)) τ 1 = frameSpeed (openFrame e U) c τ 1 := by
  have h1 := (openFrame e U).isFrame.coeff_sum_eq
    (fun u => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (mem_univ (c τ))
  have h2 := mfderiv_comp τ (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    ((hc τ).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  funext a
  refine Eq.trans ?_ (coeff_sum_frame e (c τ : M) (frameSpeed (openFrame e U) c τ 1) a)
  exact congrArg (e.isFrame.coeff a (c τ : M)) ((DFunLike.congr_fun h2 (1 : ℝ)).trans h1)

end FurtherProofs.InstantonKnot
