/-
Lemmas of `TorusDiagram`, with lighter imports.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# The pointed diagram of a grid diagram

The lemmas of `FloerAnalysis.Grid.TorusDiagram` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Grid.isOfType_angleTorus'`
* `FloerAnalysis.Grid.isSmoothEmbedding_of_velocity'`
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer

open scoped Manifold ContDiff Real

variable {n : ℕ}

/-- A smooth closed curve of non-zero velocity on the torus is a smoothly embedded circle when
it is injective. -/
theorem isSmoothEmbedding_of_velocity' {c : Circle → AngleTorus} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) hinj hc hv

/-- The torus of two angles is a closed surface of genus one. -/
theorem isOfType_angleTorus' : Surface.IsOfType AngleTorus 1 0 0 :=
  Surface.isOfType_torus

end FloerAnalysis.Grid
