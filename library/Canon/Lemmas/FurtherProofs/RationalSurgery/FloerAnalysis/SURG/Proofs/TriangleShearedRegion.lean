/-
The small triangle between two graphs and a strand.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns

/-!
# The triangle between two graphs

In the coordinates sheared by a flat graph `f` that graph is the axis and a strand is still a
strand.  So two flat graphs that part at `θ` bound with the strand the region of a small
translate, with its vertices at their crossings with the strand and at `θ`.

## Main results

* `FloerAnalysis.Surgery.bandArea_self`: the orientation of coordinates at their own point.
-/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold
open Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

/-- The orientation of coordinates read in the chart at the point is that of their derivative. -/
theorem bandArea_self {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    {p : ℝ × ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p) :
    bandArea G (G p) p = signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))) := by
  have e : fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p := by
    rw [h.mfderiv]
    simp [mfld_simps, Function.comp_def]
    rfl
  rw [bandArea, e]
  rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
