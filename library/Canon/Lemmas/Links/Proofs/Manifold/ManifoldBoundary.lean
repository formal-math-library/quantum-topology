import Canon.Lemmas.SharedLemmasB.Proofs.CoordinateBoundary
import Canon.Geometry.Manifold.Topological
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# The boundary of a manifold, in a coordinate space and intrinsically

The boundary of a manifold is defined in the library in two ways. For a subset `M` of a coordinate
space `ℝ^A`, `CoordinateSpace.manifoldBoundary M n` consists of the points of `M` near which no
smooth regular parametrization by an open subset of `ℝⁿ` exists. For a topological space `X`,
`Canon.manifoldBoundary n X` consists of the points without a neighbourhood homeomorphic to an open
subset of `ℝⁿ`. On smooth manifolds with boundary in `ℝ^A` the two are the same set.

## Main results

* `Published.Links.ManifoldBoundary.manifoldBoundary_eq_image`: the two boundaries of a smooth
  manifold with boundary in a coordinate space agree.
* `Published.Links.ManifoldBoundary.apply_mem_manifoldBoundary_iff`: the same for a space that is
  homeomorphic to such a manifold.
* `Published.Links.ManifoldBoundary.image_manifoldBoundary_subset`: for an arbitrary subset one
  inclusion holds.
* `Published.Links.ManifoldBoundary.exists_manifoldBoundary_ne`: for a subset with a corner the
  inclusion can be strict.
* `Published.Links.ManifoldBoundary.manifoldBoundary_eq_topology`: for every space the intrinsic
  boundary is `Topology.manifoldBoundary`.
-/

open Set

namespace Published.Links.ManifoldBoundary

variable {A : Type*} {M : Set (A → ℝ)} {n : ℕ}

/-- **The two boundaries agree.** For a smooth `n`-dimensional manifold with boundary `M` in a
coordinate space, the boundary `CoordinateSpace.manifoldBoundary M n` is the set of the points of
the boundary `Canon.manifoldBoundary n M` of the topological space `M`. -/
theorem manifoldBoundary_eq_image (hM : CoordinateSpace.IsSmoothManifoldWithBoundary M n) :
    CoordinateSpace.manifoldBoundary M n = Subtype.val '' Canon.manifoldBoundary n M :=
  SharedLemmasB.CoordinateBoundary.manifoldBoundary_eq_image hM

/-- A homeomorphism `e` of a topological space `X` onto a smooth manifold with boundary `M` in a
coordinate space carries the boundary `Canon.manifoldBoundary n X` onto the boundary
`CoordinateSpace.manifoldBoundary M n`. -/
theorem apply_mem_manifoldBoundary_iff {X : Type*} [TopologicalSpace X] (e : X ≃ₜ M)
    (hM : CoordinateSpace.IsSmoothManifoldWithBoundary M n) (x : X) :
    (e x : A → ℝ) ∈ CoordinateSpace.manifoldBoundary M n ↔ x ∈ Canon.manifoldBoundary n X := by
  rw [manifoldBoundary_eq_image hM, Subtype.val_injective.mem_set_image,
    ← Canon.image_manifoldBoundary e, e.injective.mem_set_image]

/-- For an arbitrary subset `M` of a coordinate space, the points of `Canon.manifoldBoundary n M`
belong to `CoordinateSpace.manifoldBoundary M n`: a smooth parametrization is a chart. -/
theorem image_manifoldBoundary_subset :
    Subtype.val '' Canon.manifoldBoundary n M ⊆ CoordinateSpace.manifoldBoundary M n := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.2, fun ⟨_, φ, ho, hφ⟩ =>
    hx (SharedLemmasB.CoordinateBoundary.mem_interior_of_isOpen φ ho hφ)⟩

/-- The inclusion can be strict for a subset that is no smooth manifold: the graph of the absolute
value in the plane is homeomorphic to the line, so `Canon.manifoldBoundary` is empty, while its
corner belongs to `CoordinateSpace.manifoldBoundary`. -/
theorem exists_manifoldBoundary_ne : ∃ M : Set (Fin 2 → ℝ),
    Canon.manifoldBoundary 1 M = ∅ ∧ (0 : Fin 2 → ℝ) ∈ CoordinateSpace.manifoldBoundary M 1 :=
  ⟨_, SharedLemmasB.CoordinateBoundary.manifoldBoundary_absGraph,
    SharedLemmasB.CoordinateBoundary.zero_mem_manifoldBoundary_absGraph⟩

/-- For every topological space, `Canon.manifoldBoundary` is also the boundary
`Topology.manifoldBoundary`, the set of the points without an open neighbourhood homeomorphic
to `ℝⁿ`. -/
theorem manifoldBoundary_eq_topology (n : ℕ) (X : Type*) [TopologicalSpace X] :
    Canon.manifoldBoundary n X = Topology.manifoldBoundary n X :=
  congrArg compl (Set.ext fun _ => TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.symm)

end Published.Links.ManifoldBoundary
