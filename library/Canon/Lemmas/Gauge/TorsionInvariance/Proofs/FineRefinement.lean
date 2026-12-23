/-
A triangulation with frames whose simplices are small for two given triangulations.
-/
import Canon.Bridge.Proofs.Gauge.TorsionExistence.FineTriangulation
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Near
import Canon.Lemmas.Gauge.MilnorTorsion.CoverPotentials
import Canon.Lemmas.Gauge.TorsionExistence.StarFrames

/-!
# Fine refinements with frames

A triangulated space has for every open cover a triangulation with the closures of the open stars of
the vertices in members of the cover.  So for two triangulations of a manifold with a connection
that has local parallel frames there is a third one that has a system of frames and is so fine that
every simplex lies in a set of close points for both.

## Main results

* `Gauge.exists_closure_openStarB_subset`: the triangulation for an open cover.
* `Gauge.exists_fine_frameSystem`: the triangulation for two triangulations.
-/

noncomputable section

namespace Gauge

open Set Metric Filter Topology SpineCalculus.Singular SingularSubdivision IsReidemeisterTorsion
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

variable {M : Type*} [TopologicalSpace M]

/-- A closed simplex lies in the closure of the open star of each of its vertices. -/
theorem range_toSingular_subset_closure_openStarB {T : TriangulationB M} {k : ℕ} (s : T.Simplex k)
    (i : Fin (k + 1)) : range s.toSingular ⊆ closure (openStarB T {s.vertex i}) := by
  rintro _ ⟨p, rfl⟩
  let c := (stdSimplex.segmentPath p (stdSimplex.vertex (S := ℝ) i)).map s.toSingular.continuous
  have h0 : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (s.toSingular p)) := by
    have h := c.continuous.tendsto 0
    rw [c.source] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  refine s.toSingular_mem_openStarB (Finset.singleton_subset_iff.2 (s.vertex_mem i))
    fun j hj => ?_
  obtain rfl : j = i := s.vertex.injective (Finset.mem_singleton.1 hj)
  have ht' : (0 : ℝ) < t := ht
  have h1 : 0 ≤ (1 - (t : ℝ)) * p j := mul_nonneg (sub_nonneg.2 t.2.2) (p.2.1 j)
  have h2 : (stdSimplex.vertex (S := ℝ) j : Fin (k + 1) → ℝ) j = 1 := by simp
  change (1 - (t : ℝ)) * p j + t * (stdSimplex.vertex (S := ℝ) j : Fin (k + 1) → ℝ) j ≠ 0
  rw [h2, mul_one]
  exact (add_pos_of_nonneg_of_pos h1 ht').ne'

/-- **Triangulations subordinate to an open cover.**  A triangulated space has for every open cover
a triangulation with the closure of the open star of each vertex in a member of the cover. -/
theorem exists_closure_openStarB_subset (T : TriangulationB M) {ι : Type*} {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ S : TriangulationB M, ∀ v, ∃ i, closure (openStarB S {v}) ⊆ U i := by
  have : CompactSpace M := T.toHomeomorph.compactSpace (X := T.complex.stdRealization)
  have : TopologicalSpace.MetrizableSpace M := T.toHomeomorph.symm.isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    fun x _ => mem_iUnion.2 (hcov x)
  obtain ⟨S, hS⟩ := exists_fine_subdivision ⟨T.numVertices, T.complex, T.toHomeomorph⟩ (half_pos hδ)
  refine ⟨S, fun v => ?_⟩
  obtain ⟨x, hx⟩ := hS v
  obtain ⟨i, hi⟩ := h x (mem_univ x)
  exact ⟨i, (closure_mono hx).trans (closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hδ)).trans hi))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}

/-- **Fine refinements with frames.**  For two triangulations of a manifold with a connection that
has local parallel frames there is a third one with a system of frames, each simplex of which lies
in sets of close points for both. -/
theorem exists_fine_frameSystem (hA : HasLocalFrames A B r) (T T' : TriangulationB M) :
    ∃ (S : TriangulationB M) (e : Finset (Fin S.numVertices) → Fin r → M → 𝔸)
      (g : Finset (Fin S.numVertices) → Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B S e g ∧
      (∀ k (s : S.Simplex k), IsSmall (nearSets T) (s.toSingular : C(Splx k, M))) ∧
      ∀ k (s : S.Simplex k), IsSmall (nearSets T') (s.toSingular : C(Splx k, M)) := by
  choose W hW hxW e he using hA
  have hnear : ∀ (T : TriangulationB M) x, ∃ V : nearSets T, x ∈ interior V.1 := fun T x => by
    obtain ⟨V, hV, hx⟩ := mem_iUnion₂.1 ((interior_nearSets T).symm ▸ mem_univ x)
    exact ⟨⟨V, hV⟩, hx⟩
  obtain ⟨S, hS⟩ := exists_closure_openStarB_subset T
    (U := fun i : M × nearSets T × nearSets T' => W i.1 ∩ (interior i.2.1.1 ∩ interior i.2.2.1))
    (fun i => (hW _).inter (isOpen_interior.inter isOpen_interior)) fun x => by
      obtain ⟨V, hV⟩ := hnear T x
      obtain ⟨V', hV'⟩ := hnear T' x
      exact ⟨⟨x, V, V'⟩, hxW x, hV, hV'⟩
  choose i hi using hS
  obtain ⟨e, g, hFS⟩ := exists_isFrameSystem (A := A) (B := B) (r := r) (T := S) fun s hs => by
    obtain ⟨v, hv⟩ := S.nonempty_of_mem s (mem_faces.1 hs)
    exact ⟨W (i v).1, hW _, (openStar_anti S (Finset.singleton_subset_iff.2 hv)).trans
      (subset_closure.trans ((hi v).trans inter_subset_left)), _, he _⟩
  have hs := fun k (s : S.Simplex k) => (range_toSingular_subset_closure_openStarB s 0).trans
    ((hi (s.vertex 0)).trans inter_subset_right)
  exact ⟨S, e, g, hFS, fun k s => ⟨_, (i (s.vertex 0)).2.1.2,
    (hs k s).trans (inter_subset_left.trans interior_subset)⟩, fun k s =>
    ⟨_, (i (s.vertex 0)).2.2.2, (hs k s).trans (inter_subset_right.trans interior_subset)⟩⟩

end Gauge

end
