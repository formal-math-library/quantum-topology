/-
Lemmas of `FingerEnd`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# The finger diagram and the free stabilisation

The lemmas of `FloerAnalysis.BP.FingerEnd` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.BP.IsDisc.comp_diffeomorph'`
-/

open Set Function Metric Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A disc followed by a diffeomorphism that preserves orientation. -/
theorem IsDisc.comp_diffeomorph' {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) : IsDisc (e ∘ φ) O :=
  ⟨hφ.isOpen, e.contMDiff.comp_contMDiffOn hφ.contMDiffOn, fun a ha b hb h =>
    hφ.injOn ha hb (e.injective h), fun z hz => det_mfderiv_comp_pos (hφ.mdifferentiableAt hz)
      (e.contMDiff.mdifferentiable (by simp) _) (hφ.det_pos z hz) (he _)⟩

end FloerAnalysis.BP

end
