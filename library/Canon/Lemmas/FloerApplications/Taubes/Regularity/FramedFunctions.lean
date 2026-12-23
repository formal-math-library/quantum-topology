/-
The normal sections along a framed holomorphic curve as functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndFrames

/-!
# Functions along framed curves

In the frame of a framed curve the admitted normal sections and right-hand sides of its normal
operator are functions on the punctured surface.

## Main results

* `FarFloer.Taubes.IsFramedCurve.bijOn`
-/

universe u

open EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The functions of a framed curve** are the normal sections and the normal forms. -/
theorem IsFramedCurve.bijOn [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e X T A) :
    BijOn (frameSection α J v e) (surfaceFields v σ) (normalSections α J fun _ : Unit => v) ∧
      BijOn (frameForm α J v e X) (surfaceFields v σ) (normalTargets α J fun _ : Unit => v) ∧
      ((fun q f => q (frameSection α J v e f)) '' normalForms fun _ : Unit => v) =
        surfaceForms v := by
  obtain ⟨ψ, k, hψ, he⟩ := hv.exists_isLineFrame
  obtain ⟨C, m, hC⟩ := hψ.exists_isFrameOn
  exact bijOn_frameSection hα hn hJ hv.isCurve hv.injective_curveDeriv
    (fun p hp => ⟨(hC p hp).1, (hC p hp).2.1⟩) hψ.contMDiff hψ.contact_apply he hv.isSurfaceField

/-- The frame has no zeros. -/
theorem IsFramedCurve.ne_zero (hv : IsFramedCurve α J v σ l e X T A) (z : v.Domain)
    (hz : z ∈ v.interior) : e z ≠ 0 := by
  obtain ⟨ψ, k, -, he⟩ := hv.exists_isLineFrame
  exact he.ne_zero z hz

end FarFloer.Taubes
