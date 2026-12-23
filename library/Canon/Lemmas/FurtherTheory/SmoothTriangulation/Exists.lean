/-
Closed smooth manifolds have triangulations of class `C¹`.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Extension
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Image
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Whitehead's theorem for closed manifolds

A closed smooth manifold is embedded in a Euclidean space.  It is covered by finitely many graphs,
and a patch is enlarged by one graph after the other until it covers the manifold.

## Main results

* `FurtherTheory.SmoothTriangulation.exists_isOfClass_one`: every closed smooth manifold has a
  triangulation of class `C¹`.
-/

open Set Filter Manifold Topology
open scoped ContDiff

namespace FurtherTheory.SmoothTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M]

/-- **Whitehead's theorem.**  A closed smooth manifold has a triangulation of class `C¹`. -/
theorem exists_isOfClass_one : ∃ T : TriangulationB M, T.IsOfClass I 1 := by
  classical
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  choose π g y₀ r V hr hg hπ hgx hV hMV using fun x =>
    exists_graph he hemb.isInducing x (hinj x)
  -- finitely many half balls cover the manifold
  let W : M → Set M := fun x => e ⁻¹' (V x ∩ π x ⁻¹' Metric.ball (y₀ x) (r x / 2))
  have hWo : ∀ x, IsOpen (W x) := fun x =>
    ((hV x).inter (Metric.isOpen_ball.preimage (π x).continuous)).preimage he.continuous
  have hxW : ∀ x, x ∈ W x := fun x => by
    have hx : e x ∈ range e ∩ V x := by
      rw [hMV, ← hgx]
      exact mem_image_of_mem _ (Metric.mem_ball_self (hr x))
    refine ⟨hx.2, ?_⟩
    rw [mem_preimage, ← hgx, hπ]
    exact Metric.mem_ball_self (half_pos (hr x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  -- the patches
  have key : ∀ t : Finset M, ∃ (q : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin q → ℝ))
      (h : (Fin q → ℝ) → EuclideanSpace ℝ (Fin N)), IsPatch (range e) K h ∧
        ∀ m ∈ ⋃ x ∈ t, g x '' Metric.closedBall (y₀ x) (r x / 2), h '' K.space ∈ 𝓝[range e] m := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0, ⊥, fun _ => 0, ⟨finite_empty, contDiff_const, fun x hx => ?_, 1, one_pos,
        fun x hx => ?_⟩, fun m hm => ?_⟩
      · exact absurd hx (by rw [Geometry.SimplicialComplex.space_bot]; exact notMem_empty x)
      · exact absurd hx (by rw [Geometry.SimplicialComplex.space_bot]; exact notMem_empty x)
      · simp at hm
    | insert x t hx ih =>
      obtain ⟨q, K, h, H, hA⟩ := ih
      have hAc : IsCompact (⋃ x ∈ t, g x '' Metric.closedBall (y₀ x) (r x / 2)) :=
        t.isCompact_biUnion fun x _ => (isCompact_closedBall _ _).image (hg x).continuous
      obtain ⟨q', K', h', H', hA'⟩ := H.exists_extension hAc hA (hg x) (hπ x) (hV x) (hMV x)
        (half_lt_self (hr x))
      exact ⟨q', K', h', H', by rwa [Finset.set_biUnion_insert, union_comm]⟩
  obtain ⟨q, K, h, H, hA⟩ := key t
  obtain ⟨c, hc, hexp⟩ := H.expanding
  refine exists_isOfClass_of_image he hemb.isEmbedding hinj K H.finite H.contDiff hc hexp
    (Subset.antisymm (H.mapsTo.image_subset) ?_)
  rintro _ ⟨m, rfl⟩
  obtain ⟨x, hxt, hm⟩ := mem_iUnion₂.1 (ht (mem_univ m))
  have hm' : e m ∈ g x '' Metric.ball (y₀ x) (r x) := by
    rw [← hMV]
    exact ⟨mem_range_self m, hm.1⟩
  obtain ⟨y, -, hy⟩ := hm'
  refine mem_of_mem_nhdsWithin (mem_range_self m) (hA (e m) (mem_iUnion₂.2 ⟨x, hxt, y, ?_, hy⟩))
  have := hm.2
  rw [mem_preimage, ← hy, hπ] at this
  exact Metric.ball_subset_closedBall this

end FurtherTheory.SmoothTriangulation
