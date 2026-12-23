/-
The space of almost complex structures compatible with a contact form has a countable basis.
-/
import Canon.Lemmas.GaugeAnalysis.EmbeddedContact.CompatibleBaire

/-!
# Compatible structures have a countable basis

The compatible structures on a closed three-manifold have the topology of the constant paths in the
space of smooth paths of endomorphism fields, which is second countable.

## Main results

* `FarFloer.Taubes.secondCountableTopology_compatibleStructures`
-/

open EmbeddedContact FloerAnalysis.PathSpace GaugeAnalysis.CompatibleStructure HeegaardFloer
open scoped ContDiff Manifold

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The structures on a closed three-manifold that are compatible with a one-form make a second
countable space. -/
theorem secondCountableTopology_compatibleStructures [CompactSpace M] :
    SecondCountableTopology {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} :=
  have := secondCountableTopology_smoothPaths (E := E3) (A := fun _ => values α)
  isInducing_constPath.secondCountableTopology

end FarFloer.Taubes
