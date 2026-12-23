/-
Every simplex of a triangulated three-manifold lies on a tetrahedron.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# Every face of a triangulated closed three-manifold lies on a tetrahedron

Near the barycentre of a simplex, off the closed union of the simplices that do not contain it,
there is an inner point of a simplex of the dimension of the manifold, and that simplex contains
the given one. This holds in any universe, by pulling the charts back to a homeomorphic space.

## Main results

* `LatticeConjectures.exists_tetrahedron_superset`: the tetrahedron at a simplex.
-/

open Set Topology Module AbstractSimplicialComplex
open scoped Manifold

namespace LatticeConjectures

open TriangulationB

section Vertices

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Every member of a simplex is one of its vertices. -/
theorem exists_vertex_eq {k : ℕ} {t : T.Simplex k} {v : Fin T.numVertices} (hv : v ∈ t.1) :
    ∃ j, t.vertex j = v :=
  show v ∈ Set.range (t.1.orderEmbOfFin t.2.2) by rwa [Finset.range_orderEmbOfFin]

/-- A facet contained in a simplex is one of its faces. -/
theorem exists_face_eq_of_subset {d : ℕ} {t : T.Simplex d} {s : T.Simplex (d + 1)}
    (h : t.1 ⊆ s.1) : ∃ i, s.face i = t :=
  -- the statement depends only on the complex, so may be read on its realisation
  Simplex.exists_face_eq (T := ofHomeomorph T.complex (Homeomorph.refl _)) (t := t) (s := s) h

end Vertices

/-- A simplex through the barycentre of a simplex contains it. -/
theorem subset_of_toSingular_eq_barycenter {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} {k n : ℕ} {t : T.Simplex k} {u : T.Simplex n}
    {y : stdSimplex ℝ (Fin (n + 1))}
    (hy : u.toSingular y = t.toSingular stdSimplex.barycenter) : t.1 ⊆ u.1 := fun v hv => by
  obtain ⟨j, rfl⟩ := exists_vertex_eq hv
  by_contra hv'
  have h2 := congrFun (Simplex.map_vertex_eq_of_toSingular_eq hy) (t.vertex j)
  rw [t.map_vertex_apply, (AbstractSimplicialComplex.map_mem_closedFace u.vertex
    (Finset.orderEmbOfFin_mem _ _) y).2 _ hv'] at h2
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h2.symm

/-- Every simplex of a triangulated manifold without boundary lies on one of top dimension. -/
theorem exists_top_superset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
    (T : TriangulationB M) {d k : ℕ} (hd : finrank ℝ E = d) (t : T.Simplex k) :
    ∃ s : T.Simplex d, t.1 ⊆ s.1 := by
  classical
  subst hd
  have : T2Space M := T.toHomeomorph.t2Space
  let K : Set M := ⋃ d ∈ Finset.range (finrank ℝ E + 1),
    ⋃ u ∈ (Finset.univ.filter fun u : T.Simplex d => ¬ t.1 ⊆ u.1), Set.range u.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun d _ =>
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun u _ =>
      (isCompact_range u.toSingular.continuous).isClosed
  have hxK : t.toSingular stdSimplex.barycenter ∉ K := fun hx => by
    obtain ⟨d, -, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨u, hu, y, hy⟩ := Set.mem_iUnion₂.1 hx
    exact (Finset.mem_filter.1 hu).2 (subset_of_toSingular_eq_barycenter hy)
  obtain ⟨s, b, -, hb⟩ := T.exists_simplex_toSingular_mem
    (BoundarylessManifold.isInteriorPoint (I := I))
    (hK.isOpen_compl.mem_nhds hxK)
  exact ⟨s, by_contra fun hs => hb (Set.mem_iUnion₂.2 ⟨finrank ℝ E, Finset.self_mem_range_succ _,
    Set.mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, b, rfl⟩⟩)⟩

/-- **Every simplex of a triangulated closed three-manifold lies on a tetrahedron.** -/
theorem exists_tetrahedron_superset {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (τ : TriangulationB Y) {k : ℕ}
    (t : τ.Simplex k) : ∃ s : τ.Simplex 3, t.1 ⊆ s.1 := by
  have : Small.{0} Y :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) Y
  let e : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  let T := TriangulationB.ofHomeomorph τ.complex (τ.toHomeomorph.trans e.symm)
  obtain ⟨s, hs⟩ := exists_top_superset (I := 𝓡 3) T (finrank_euclideanSpace_fin (n := 3)) t
  exact ⟨s, hs⟩

end LatticeConjectures
