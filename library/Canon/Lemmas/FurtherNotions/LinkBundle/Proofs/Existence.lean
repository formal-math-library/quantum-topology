import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Glue
import Canon.Lemmas.Topology.PartitionOfUnityRefinement

/-!
# Bundles over paracompact labels embed in `ℝ^∞`

Over a paracompact space of labels every bundle of closed manifolds with singularities embeds in
`ℝ^∞`, fibre by fibre, so it is the bundle of a singularity datum.

## Main results

* `FurtherNotions.LinkBundle.BundleAtlas.exists_isEmbedding`: the embedding.
* `FurtherNotions.LinkBundle.BundleAtlas.exists_singularityDatum`: the singularity datum.
-/

open CobordismSingularities Filter Set

open scoped Topology

noncomputable section

namespace FurtherNotions.LinkBundle

open FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X}

namespace BundleAtlas

variable (A : BundleAtlas E)

/-- The placements of a bundle embed it on their domains. -/
theorem isEmbeddingAt_chart {x y : (topBundle X).Base} (hy : y ∈ A.dom x) :
    A.IsEmbeddingAt id (A.chart x) y :=
  ⟨fitsAt_of_isBundleAt (A.isBundleAt x y hy), A.isSmoothAlong y x y ⟨A.mem_dom y, hy⟩,
    A.isSmoothAlong x y y ⟨hy, A.mem_dom y⟩⟩

/-- **Every bundle over a paracompact space of labels embeds in `ℝ^∞`.** -/
theorem exists_isEmbedding [T2Space (topBundle X).Base] [ParacompactSpace (topBundle X).Base] :
    ∃ e : E.Placement (topBundle X).Base, A.IsEmbedding id e := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ A.dom A.isOpen_dom
    fun x _ => mem_iUnion.2 ⟨x, A.mem_dom x⟩
  obtain ⟨r, W, a, -, hne, hN, -, hrW, ha⟩ := ρ.exists_seq_refinement
  refine ⟨A.glue id (fun m => r m) fun m j x => A.chart (a m x) j x, fun x => ?_⟩
  obtain ⟨V, hV, N, hVN⟩ := hN x
  refine isEmbeddingAt_glue continuous_id (fun m => (r m).continuous) (N := N)
    (eventually_of_mem hV fun y hy m hm => hVN m hm y hy) (hne x) fun m hm => ?_
  obtain ⟨h1, h2⟩ := ha m x (hrW m hm)
  refine (A.isEmbeddingAt_chart (x := a m x) (hρ _ (subset_tsupport _ h1))).congr ?_
  filter_upwards [h2] with y hy j v _
  rw [hy]

/-- **Every bundle over a paracompact space of labels of a datum** gives, in an embedding, a
singularity datum. -/
theorem exists_singularityDatum [T2Space (topBundle X).Base] [ParacompactSpace (topBundle X).Base]
    (hk : k + 1 ≤ n) (hX : (X.truncate k (Nat.le_succ k)).IsDatumShape) :
    ∃ e : E.Placement (topBundle X).Base, A.IsEmbedding id e ∧
      ∃ D : StructuredSingularityDatum n (k + 1), D.toStructuredShape = place e := by
  obtain ⟨e, he⟩ := A.exists_isEmbedding
  obtain ⟨h1, h2, h3⟩ := he.isDatumShape hk hX
  exact ⟨e, he,
    { length_le := h1
      bundle := (place e).bundle
      link := (place e).link
      linkWall := (place e).linkWall
      isLink := h2
      isLinkBundle := h3 }, rfl⟩

end BundleAtlas

end FurtherNotions.LinkBundle
