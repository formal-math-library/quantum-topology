/-
A cube of resolutions with one ball in Euclidean 3-space and its saddles.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle

/-!
# A cube of resolutions with one ball

The three links of the example form a cube of resolutions in `ℝ³` attached to the unit ball, and
the collared saddles give it saddle data: the edge surface from the link `j` to the link `j - 1`
is `exampleSurface j` over the times `[0, 1]`.

## Main definitions and results

* `InstantonFloer.CubeExample.exampleCube`, `exampleSaddle`: the cube and its saddle data.
* `InstantonFloer.CubeExample.edgeSurface_exampleSaddle`: the edge surface of a real edge.
* `InstantonFloer.CubeExample.cylindricalCompletion_exampleSaddle`: its completion is the whole
  of `exampleSurface j`.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace InstantonFloer.CubeExample

/-- Euclidean 3-space as an oriented 3-manifold. -/
abbrev euclideanSpace : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := EuclideanSpace ℝ (Fin 3)
  orientation := Manifold.Orientation.euclidean 3

/-- **Example.**  The cube of resolutions of the example. -/
def exampleCube : CubeOfResolutions euclideanSpace 1 where
  link w := exampleSet (w 0)
  ball _ := id
  isCube := by
    obtain ⟨n, K, hK⟩ := exists_links
    exact ⟨n, K, hK, isCubeOfResolutionsWith_exampleSet hK⟩

/-- Where the vertex goes down, the surface put together from the pieces is the surface of the
edge. -/
theorem pieceSurface_exampleCube {v u : Fin 1 → ZMod 3} (h : v 0 = u 0 + 1) :
    exampleCube.pieceSurface (fun _ => examplePiece) v u = exampleSlab (v 0) := by
  have hset : {i : Fin 1 | v i = u i + 1} = {0} := by
    ext i
    simp [Subsingleton.elim i 0, h]
  rw [CubeOfResolutions.pieceSurface, hset]
  ext ⟨p, t⟩
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left,
    exampleCube, image_id, exampleSlab, mem_union, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff,
    mem_ofPred_eq, Prod.map_id, mem_examplePiece]
  constructor
  · rintro (⟨⟨hp, hn⟩, ht⟩ | ⟨ht, hn, he⟩)
    · exact ⟨ht, Or.inr ⟨mem_univ _, ((Set.ext_iff.1 (exampleSet_diff_closedBall _) p).1
        ⟨hp, by rwa [mem_closedBall_zero_iff]⟩).1⟩⟩
    · exact ⟨ht, Or.inl ⟨hn, he⟩⟩
  · rintro ⟨ht, hx⟩
    rcases le_or_gt ‖p‖ 1 with hn | hn
    · exact Or.inr ⟨ht, hn,
        (mem_exampleSurface_iff_inner _ (by dsimp only; nlinarith [norm_nonneg p])).1 hx⟩
    · refine Or.inl ⟨⟨Or.inr ?_, hn.not_ge⟩, ht⟩
      exact (hx.resolve_left fun h' => hn.not_ge h'.1).2

/-- Where the vertex stays, the surface is the product. -/
theorem pieceSurface_exampleCube_self (v : Fin 1 → ZMod 3) :
    exampleCube.pieceSurface (fun _ => examplePiece) v v = exampleSet (v 0) ×ˢ Icc (0 : ℝ) 1 := by
  simp [CubeOfResolutions.pieceSurface, exampleCube]

/-- **Example.**  The collared saddles of the cube. -/
def exampleSaddle : CubeSaddleData exampleCube where
  piece _ := examplePiece
  isEdge v u hvu := by
    obtain ⟨n, K, hK⟩ := exists_links
    refine ⟨n, K, hK, ?_⟩
    by_cases h : v 0 = u 0 + 1
    · rw [pieceSurface_exampleCube h]
      exact isEdgeCobordism_exampleSlab hK h
    · obtain rfl : v = u := funext fun i => by
        rw [Subsingleton.elim i 0]
        exact (hvu 0).resolve_right h
      rw [pieceSurface_exampleCube_self]
      refine ⟨isCubeOfResolutionsWith_exampleSet hK, fun i => Or.inl rfl, ?_, ?_, ?_,
        fun i hi => absurd hi (by simp), by rw [← hK]; exact Knot.isSlabSurface_carrier_prod _⟩
      · ext p
        simp [hK]
      · ext p
        simp [hK]
      · simp [hK]

/-- The edge surface of an edge that goes down at the ball. -/
theorem edgeSurface_exampleSaddle {v u : Fin 1 → ℤ} (h : v 0 = u 0 + 1) :
    exampleSaddle.edgeSurface v u =
      exampleSurface (v 0 : ZMod 3) ∩ Icc (0 : ℝ) 1 ×ˢ univ := by
  have hc : ((v 0 : ℤ) : ZMod 3) = ((u 0 : ℤ) : ZMod 3) + 1 := by rw [h]; push_cast; rfl
  rw [CubeSaddleData.edgeSurface, show exampleSaddle.piece = fun _ => examplePiece from rfl,
    pieceSurface_exampleCube (v := fun i => (v i : ZMod 3)) (u := fun i => (u i : ZMod 3)) hc]
  ext x
  simp [exampleSlab, and_comm]

/-- The completion of the edge surface is the whole surface of the example. -/
theorem cylindricalCompletion_exampleSaddle {v u : Fin 1 → ℤ} (h : v 0 = u 0 + 1) :
    cylindricalCompletion (exampleSaddle.edgeSurface v u) (exampleCube.linkAt v)
      (exampleCube.linkAt u) = exampleSurface (v 0 : ZMod 3) := by
  have hu : ((u 0 : ℤ) : ZMod 3) = ((v 0 : ℤ) : ZMod 3) - 1 := by rw [h]; push_cast; ring
  rw [edgeSurface_exampleSaddle h]
  ext ⟨t, p⟩
  simp only [cylindricalCompletion, CubeOfResolutions.linkAt, exampleCube, mem_union, mem_prod,
    mem_inter_iff, mem_Iic, mem_Ici, mem_univ, and_true, mem_Icc, hu]
  constructor
  · rintro ((⟨ht, hp⟩ | ⟨hx, -⟩) | ⟨ht, hp⟩)
    · exact (mem_exampleSurface_of_le _ (ht.trans (by norm_num)) p).2 hp
    · exact hx
    · exact (mem_exampleSurface_of_ge _ (le_trans (by norm_num) ht) p).2 hp
  · intro hx
    rcases le_total t 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨h0, (mem_exampleSurface_of_le _ (h0.trans (by norm_num)) p).1 hx⟩)
    rcases le_total t 1 with h1 | h1
    · exact Or.inl (Or.inr ⟨hx, h0, h1⟩)
    · exact Or.inr ⟨h1, (mem_exampleSurface_of_ge _ (le_trans (by norm_num) h1) p).1 hx⟩

end InstantonFloer.CubeExample
