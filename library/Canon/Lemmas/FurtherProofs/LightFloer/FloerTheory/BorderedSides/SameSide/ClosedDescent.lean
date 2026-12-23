/-
Lemmas of `ClosedDescent`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Sutured.Slides.Capping
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The descent on a closed surface

The lemmas of `FloerTheory.BorderedSides.Proofs.SameSide.ClosedDescent`
that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedSides.preconnectedSpace_capped'`
-/

open Set Function Filter Topology Metric FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n m : ℕ}

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The surface capped along a system is connected. -/
theorem preconnectedSpace_capped' {γ : Fin n → Circle → X} (hγ : MOV.IsSystem ∅ γ)
    (C : Capping γ) : PreconnectedSpace C.Surface := by
  refine ⟨?_⟩
  rw [← (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_range C.centre)).closure_eq]
  refine IsPreconnected.closure ?_
  rw [show (range C.centre)ᶜ = C.incl '' (⋃ i, range (γ i))ᶜ from C.image_incl.symm]
  exact hγ.isPreconnected_compl.image _ C.contMDiffOn_incl.continuousOn

end FloerTheory.BorderedSides

end
