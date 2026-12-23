/-
The class of a generator of a diagram without circles.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic

/-!
# Generators without crossings

A balanced diagram without circles has one generator, and no point of the manifold is a crossing
of it.

## Main results

* `FarFloer.Sutured.hasClassAt_empty`: its class is the class of no crossings.
-/

open scoped Manifold ContDiff
open Set Sutured

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- A generator without crossings has the class of no crossings. -/
theorem hasClassAt_empty (h : D.size = 0) {x : D.Generator} {s : γ.Spinc}
    (hs : D.IsGeneratorSpinc x s) : D.HasClassAt ∅ s := by
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
  exact ⟨x, p, hp, range_eq_empty _, hs⟩

end FarFloer.Sutured
