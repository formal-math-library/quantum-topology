import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BodyChartImage
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.Covering
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.SlabTubes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexSurfaceExists

/-!
# The topological cell system of a cellulated space

For every drawing of the thickened graph of a cellulation the inverse of the map onto the bodies,
slabs along the tubes and one ball for each three-cell are a topological cell system of the
cellulated space that is the model of the middle at the middle of each edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_isTopCellSystem`: the system.
-/

open CombinatorialMapB Function Set Topology

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] [Nonempty D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- **The system.** -/
theorem exists_isTopCellSystem (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) (G : ThickGraph Γ) :
    ∃ (ι : Type u) (N K : Set (ℝ × ℝ × ℝ)) (j : ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u))
      (slab : P → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u))
      (ball : ι → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u)),
      Finite ι ∧ IsTopCellSystem G (G.slabTube L) N K G.collarBody j slab ball ∧
        ∀ e, ∀ q ∈ middleBox, j (G.bandMap e q) = L.bandModel hmid G.tail e q := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert fun v => ⟨G.base v, G.vert_base v⟩
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  have : Nonempty L.cellulatedSpace := by
    obtain ⟨d⟩ := ‹Nonempty D›
    obtain ⟨t, ht⟩ := hmid (Γ.edge d)
    exact ⟨L.toCellulatedSpace (⟨⟨d, false, t, ⟨0, Nat.pos_of_ne_zero ht⟩⟩, rfl⟩, true)
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  obtain ⟨H, hH, hstrip⟩ := G.exists_isVertexSurface L hL.1
  set j := G.bodyChart L H
  have hchart := isOpenEmbedding_bodyChart hH hL.1
  have himage := image_bodyChart_collarBody hH hL.1
  obtain ⟨ρ, hρ, hcore⟩ := exists_core_level hH hL.1
  obtain ⟨ang, hang⟩ := exists_isSlabAngle hstrip hH
    (j := j) fun y hy => bodyChart_bodyMap hH hL.1 (le_of_lt hy)
  obtain ⟨slab, hslab, hdisj, hannulus, hinner, hreach⟩ := hang.exists_slabs hchart
    fun q hq => himage.subset (mem_image_of_mem j hq)
  have hΩK : G.collarBody ⊆ G.closedBodyAt (21 / 32) :=
    (G.bodyAt_mono (by norm_num) (by norm_num) (by norm_num)).trans
      (G.bodyAt_subset_closedBodyAt (by norm_num))
  have hK : G.closedBodyAt (21 / 32) ⊆ G.bodyAt (11 / 16) :=
    G.closedBodyAt_subset_bodyAt (by norm_num) (by norm_num) (by norm_num)
  have hopen : IsOpen (thinPart j G.collarBody slab) :=
    isOpen_thinPart_of_embeddings (G.isOpen_bodyAt (by norm_num)) (G.isOpen_bodyAt (by norm_num))
      (hΩK.trans hK) hchart ((isOpen_lt continuous_planarNorm continuous_const).inter
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))) slabDom_subset_slabWide hslab
  have hbody : ∀ y, L.cellLevel y < innerLevel → y ∈ thinPart j G.collarBody slab :=
    fun y hy => Or.inl (himage.symm.subset hy)
  have htwo : ∀ y, SimplexGluing.coordinate (c := L.change) 3 y = 0 →
      y ∈ thinPart j G.collarBody slab := fun y hy => by
    rcases lt_or_ge (L.cellLevel y) innerLevel with h | h
    · exact hbody y h
    · obtain ⟨p, hp⟩ := hreach y hy h
      exact Or.inr (mem_iUnion.2 ⟨p, hp⟩)
  obtain ⟨ball, hball, hballs, havoid, hcover⟩ := L.exists_covering hL
    (hρ.trans (by norm_num [innerLevel])) hopen htwo fun y hy => hbody y (lt_of_le_of_lt hy hρ)
  refine ⟨_, _, _, j, slab, ball, L.finite_threeCells, ⟨G.isOpen_bodyAt (by norm_num),
    G.bodyAt_subset_region (by norm_num), G.isCompact_closedBodyAt (by norm_num), hK,
    G.isOpen_bodyAt (by norm_num), hΩK, G.core_subset_bodyAt (by norm_num),
    fun p => isPositiveMap_slabTube p, fun p q hq hr => slabTube_mem_bodyAt p hq hr,
    fun p q hq hr => slabTube_mem_closedBodyAt p hq hr,
    fun p q hq hr => (slabTube_mem_collarBody_iff p (slabDom_subset_slabWide hq)
      (lt_trans (by norm_num) hr)).2 hr,
    fun p q hq hr => slabTube_notMem_core p (slabDom_subset_slabWide hq)
      (lt_trans (by norm_num) hr),
    hchart, hslab, hdisj, hannulus, hinner, hball, hballs, fun K => ?_, hcover⟩,
    fun e q hq => bodyChart_bandMap hH hL.1 hmid e hq⟩
  refine (havoid K).mono_right ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hcore q hq

end LatticeConjectures.Skein.ThickGraph
