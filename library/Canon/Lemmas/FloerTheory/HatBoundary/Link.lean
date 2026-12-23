/-
The differential of the hat complex of a diagram with one basepoint.
-/
import Canon.BorderedFloer.Invariants.HatBoundary
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# The hat differential of a diagram with analytic data

A diagram with analytic data has one basepoint.  Its differential is the differential of the hat
complex of that basepoint, taken for both families of basepoints.

## Main results

* `FloerTheory.HatBoundary.hatBoundaryMap_eq_hatFloerDifferential`.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.HatBoundary

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- `hatBoundaryMap` is the differential of the hat complex with the one basepoint of the diagram
as both families of basepoints. -/
theorem hatBoundaryMap_eq_hatFloerDifferential (D : AnalyticDiagram o) (J : D.StructurePath) :
    D.hatBoundaryMap J =
      hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ => D.basepoint) J := by
  classical
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))
  rw [finsum_eq_if]
  split_ifs with h h' h'
  · rfl
  · exact (h' ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, fun _ => ⟨h.2, h.2⟩⟩).elim
  · exact (h ⟨fun μ => ⟨h'.2.1 μ, fun hμ => hμ ▸ h'.1⟩, (h'.2.2 0).1⟩).elim
  · rfl

end FloerTheory.HatBoundary
