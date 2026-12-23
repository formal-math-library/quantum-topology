import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective
import Canon.Published2.ThreeManifold.BoundaryInjective

/-!
# Boundary π₁-injective surfaces

In the proofs the boundary of a manifold consists of the points without a Euclidean neighbourhood,
officially of the points that a half-space chart sends to the bounding hyperplane. On manifolds with
boundary these are the same points, and so the two notions of a boundary π₁-injective surface agree.

## Main statements

* `Published2.Links.BoundaryInjective.manifoldBoundary_eq`: the boundary of a manifold.
* `Published2.Links.BoundaryInjective.isBoundaryPi1Injective_iff`: surfaces in 3-manifolds.
-/

namespace Published2.Links.BoundaryInjective

/-- **The boundary of a manifold.** If every point of a space has a half-space chart, the points
without a Euclidean neighbourhood are the official boundary points. -/
theorem manifoldBoundary_eq {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) :
    Canon.manifoldBoundary n X = TopManifold.boundary n X := by
  let _ : ChartedSpace (EuclideanHalfSpace n) X :=
    { atlas := Set.univ
      chartAt := fun x => (h x).choose
      mem_chart_source := fun x => (h x).choose_spec
      chart_mem_atlas := fun _ => Set.mem_univ _ }
  rw [Canon.manifoldBoundary_eq_boundary, TopManifold.boundary_eq_modelBoundary]

/-- **Boundary π₁-injective surfaces.** For a surface with boundary in a 3-manifold with boundary
the condition of the proofs is the official one. -/
theorem isBoundaryPi1Injective_iff {M : Type*} [TopologicalSpace M] {S : Set M}
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source)
    (hS : ∀ x : S, ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ Φ.source) :
    Canon.IsBoundaryPi1Injective S ↔ Published2.ThreeManifold.IsBoundaryPi1Injective S := by
  unfold Canon.IsBoundaryPi1Injective Published2.ThreeManifold.IsBoundaryPi1Injective
  rw [manifoldBoundary_eq hM, manifoldBoundary_eq hS]
  exact ⟨fun h x y α hx hy => h x y hx hy α, fun h x y hx hy α => h x y α hx hy⟩

end Published2.Links.BoundaryInjective
