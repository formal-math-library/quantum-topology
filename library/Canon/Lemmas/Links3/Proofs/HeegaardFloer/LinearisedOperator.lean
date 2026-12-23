import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.FrameChange
import Canon.Published3.HeegaardFloer.LinearisedOperator

/-!
# The linearised equation in a frame

The proofs compare a Cauchy–Riemann operator along a strip, read in a frame of the tangent spaces,
with the linearised equation of holomorphic strips at one point. This equation is the official one.

## Main results

* `Published3.Links.LinearisedOperator.isLinearizedAt_iff`
-/

open scoped Manifold Topology
open HeegaardFloer Set

namespace Published3.Links.LinearisedOperator

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The linearised equation at one point.** At a point of the strip the operator of `r` is the
linearised equation in the sense of the proofs exactly when it is the official linearised operator,
read in the frame of `r`. On the edges of the strip, where the official derivatives are one-sided,
the field has to be differentiable in the plane. -/
theorem isLinearizedAt_iff {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {ξ : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hr : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map p)
    (hξ : p.1 ∉ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun q => r.frameInChart (r.map p) q (ξ q)) p) :
    FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.IsLinearizedAt r J ξ p ↔
      r.frame p (r.operator J ξ p) =
        linearisedOperator J r.map (fun q => (r.frame q (ξ q) : Fin d → ℂ)) p := by
  have hu : UniqueDiffWithinAt ℝ strip p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp
  have hm : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip p =
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p := by
    rw [mfderivWithin_eq_mfderiv hu.uniqueMDiffWithinAt hr]
    refine hr.mfderiv.trans ?_
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  have hd : fderivWithin ℝ (fun q => r.frameInChart (r.map p) q (ξ q)) strip p =
      fderiv ℝ (fun q => r.frameInChart (r.map p) q (ξ q)) p := by
    by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · exact fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds h.1 h.2) Filter.univ_mem)
    · exact (hξ h).fderivWithin hu
  simp only [FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.IsLinearizedAt, ← hd, ← hm]
  rfl

end Published3.Links.LinearisedOperator
