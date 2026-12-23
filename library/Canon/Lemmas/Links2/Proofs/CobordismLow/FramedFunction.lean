import Canon.CobordismLow.DimensionTwo.Proofs.Framed.BoxData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Canon.Lemmas.Links2.Proofs.CobordismLow.FramedCriticalPoint

/-!
# Surfaces with a framed function

The proofs on two-dimensional cobordisms use a class of families of surfaces with frames and labels,
those for which the last time is a framed function. A label is a covector on the tangent plane. It
takes the place of the official frames of the critical points.

## Main result

* `Published2.Links.CobordismLow.mem_framedSub_iff`: the class, in terms of official frames.
-/

open CategoryTheory Canon.Bordism Filter
open _root_.CobordismLow.DimensionTwo.Framed
open _root_.CobordismLow.Opens (fieldBord value)
open _root_.CobordismLow.Slices (exists_smooth_isFrameChart fderiv_lastTime_eq_zero_iff)
open scoped ContDiff Manifold Topology

namespace Published2.Links.CobordismLow

/-- **Surfaces with a framed function.** A family `σ` of tuples of surfaces with frames and labels
lies in the class `framedSub` of the proofs exactly if every critical point of the last time on a
member has an official frame, `FramedFunction.IsFramedPoint`, with which the label agrees. The frame
is read in the smooth charts `c` of the member whose differential is the frame of the surface. -/
theorem mem_framedSub_iff {m : HigherCat.SegalGamma} {K : (Fin 2 → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord labelType).obj (m, K)).obj L) :
    framedSub.Mem σ ↔ ∀ (p : (StructuredFamily.family σ).total) (c : ℝ × ℝ → Ambient 2),
      IsFrameChart (fibre (StructuredFamily.family σ).total p.1.2) p.1.1 (value σ p).1 c →
      (∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 1) ξ) →
      fderiv ℝ (fun ξ => (c ξ).2 1) 0 = 0 → ∃ (k : ℕ) (v : Fin k → ℝ × ℝ),
        FramedFunction.IsFramedPoint 𝓘(ℝ, ℝ × ℝ) (fun ξ => (c ξ).2 1) 0 v ∧
          LabelAgrees (criticalData c (value σ p).2) v := by
  constructor
  · intro h p c hc hs h0
    exact (isDataOf_criticalData hs h0).isFramed_iff.1 (h p c hc h0)
  · intro h p c hc h0
    obtain ⟨N, hN, hfam⟩ := (StructuredFamily.family σ).isBordismFamily_total.exists_chart
    obtain ⟨D, ψ, hD, h0D, hψ, -, -, -, hc'⟩ := exists_smooth_isFrameChart σ hN hfam p
    have h0' := (fderiv_lastTime_eq_zero_iff hc').2 ((fderiv_lastTime_eq_zero_iff hc).1 h0)
    have hs : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (inclLinear 2 N (ψ ξ)).2 1) ξ := by
      filter_upwards [hD.mem_nhds h0D] with ξ hξ
      exact ((ContinuousLinearMap.proj 1).comp ((ContinuousLinearMap.snd ℝ (ℕ → ℝ)
        (Fin 2 → ℝ)).comp (inclLinear 2 N))).contDiff.contDiffAt.comp ξ
          (hψ.contDiffAt (hD.mem_nhds hξ))
    exact (criticalData_congr isOpenCondition_isFramed.isKernelDetermined p hc hc' h0).2
      ((isDataOf_criticalData hs h0').isFramed_iff.2 (h p _ hc' hs h0'))

end Published2.Links.CobordismLow
