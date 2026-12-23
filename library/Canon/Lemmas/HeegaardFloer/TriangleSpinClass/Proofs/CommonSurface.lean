/-
The common Heegaard surface of the two ends of the trace of a framed link.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation.Basic
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple

/-!
# The common surface of the two ends

A Heegaard triple subordinate to a framed link has one surface in the two ends of the trace of the
surgery.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.isSurfaceComplexStructure`: the surface of the incoming
  end is the Heegaard surface of the outgoing end.
-/

open scoped Manifold ContDiff
open HeegaardFloer Manifold Set Function

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

open FloerTheory.NegativeDefinite.TraceSquare (Plane)

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  (H : IsLinkTriple T W c h e hd)

include H in
/-- The surface of the incoming end is the Heegaard surface of the outgoing end. -/
theorem isSurfaceComplexStructure : IsSurfaceComplexStructure N.orientation D'.genus D'.lowerBody
    D'.upperBody (D'.inclusion ∘ e) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have := SmoothEmbedding.isManifold_real D'.Surface
  refine FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph e (fun x => ?_)
    D'.isDiagram.complexStructure
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e x
  have h1 := (H.isCommonSurface.1 x).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x (L.restrictScalars ℝ) :=
    ⟨h1.1, HasFDerivWithinAt.restrictScalars ℝ (f' := L) h1.2⟩
  have h3 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x) := by
    rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  rw [h2.mfderiv] at h3 ⊢
  exact det_restrictScalars_pos L fun h0 => one_ne_zero (α := ℂ)
    ((show Injective L from h3) (h0.trans (map_zero L).symm))

end FloerAnalysis.IsCobordismMap.IsLinkTriple

end
