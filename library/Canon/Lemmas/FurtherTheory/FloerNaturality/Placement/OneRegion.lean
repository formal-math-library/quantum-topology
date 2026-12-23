/-
Diagrams with one region are admissible.
-/
import Canon.HeegaardFloer.Invariance

/-!
# Diagrams with one region

When the circles of a diagram do not separate its surface, the only periodic domain is zero.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isAdmissibleFor_of_isPreconnected`: the diagram is
  admissible for every flavour.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherTheory.FloerNaturality.Placement

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A diagram with one region is admissible** for every flavour and structure. -/
theorem isAdmissibleFor_of_isPreconnected (D : AnalyticDiagram o)
    (h : IsPreconnected ((D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i))) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : D.IsAdmissibleFor f s := by
  have key : ∀ φ : M → ℤ, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y = 0 := fun φ hφ y hy => by
    rw [← hφ.1 y hy (D.inclusion D.basepoint) ((h.connectedComponentIn hy).ge
      (D.isDiagram.isPointed.basepoint_mem 0))]
    exact hφ.2.1 _ rfl
  exact ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne⟩

end FurtherTheory.FloerNaturality.Placement
