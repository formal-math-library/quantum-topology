/-
Each graph without loops has one configuration space integral.
-/
import Canon.Lemmas.Jacobi.PropagatorSeries

/-!
# Existence and uniqueness of configuration space integrals

## Main results

* `Jacobi.Diagram.existsUnique_isConfigurationIntegral`: a propagator has exactly one integral for
  each graph without loops.
-/

open scoped Manifold ContDiff

namespace Jacobi.Diagram

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Every propagator has exactly one integral for each trivalent graph without loops**: the
integrals over products of charts converge absolutely, and their sum does not depend on the
partition of unity.  A graph with a loop has none. -/
theorem existsUnique_isConfigurationIntegral (hη : ∃ e s τ, Manifold.IsPropagator o e s τ η)
    (D : Diagram (Fin m) Empty) : D.IsLoopFree ↔ ∃! r, D.IsConfigurationIntegral o η r := by
  refine ⟨fun hD => ?_, fun ⟨_, h, _⟩ => h.2.1⟩
  obtain ⟨e, s, τ, h⟩ := id hη
  simpa only [IsConfigurationIntegral, hη, hD, true_and] using
    PropagatorSeries.existsUnique_isIntegralOverConfigurations o h hD

end Jacobi.Diagram
