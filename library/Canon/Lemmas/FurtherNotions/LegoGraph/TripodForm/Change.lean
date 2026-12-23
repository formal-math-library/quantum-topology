/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Seams
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Turn

/-!
# Seams and tripods of one pair of pants

Two charts of one pair of pants which carry the standard tripod to the same edges carry the
standard seams to isotopic ones, and two standard charts with the same seams have isotopic tripods.
The isotopies fix all points off the pair of pants.

## Main results

* `FurtherNotions.LegoGraph.exists_isotopy_seams`: the tripod determines the seams.
* `FurtherNotions.LegoGraph.exists_isotopy_legs`: the seams determine the tripod.
-/

open Set Metric Jordan Surface Surface.Planar BordismPresentation
open BordismPresentation.SeamOrientation (corner edge triangle edge_subset)
open BordismPresentation.Markings (IsIsotopy exists_pushHomeo mem_open_of_apply_mem)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The triangle of seams lies in the standard pair of pants. -/
theorem triangle_subset_holedDisc : triangle ⊆ holedDisc 2 pantsHoles := fun _ hz =>
  (PantsParity.triangle_subset hz).elim (fun h => openHoledDisc_subset 2 _ h) fun h =>
    FurtherTheory.vertices_subset_holedDisc pantsHoles_spec (by norm_num)
      (PantsParity.range_corner ▸ h)

/-- The lowest points of the circles are the corners of the triangle of seams. -/
theorem corner_mem_vertices (k : Fin 3) : corner k ∈ vertices 2 pantsHoles :=
  PantsParity.range_corner ▸ mem_range_self k

/-- The legs of the standard tripod lie in the standard pair of pants. -/
theorem leg_subset_holedDisc (k : Fin 3) :
    segment ℝ (-Complex.I) (corner k) ⊆ holedDisc 2 pantsHoles :=
  (segment_subset_triangle (corner_mem_vertices k)).trans triangle_subset_holedDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Surface.Marking X} {D : Set (Set S)} {V : Set S} {φ ψ : ℂ → S}

/-- **The tripod determines the seams.**  If two charts of one pair of pants carry the standard
tripod to the same edges, an isotopy in this pair of pants carries the seams of one chart to those
of the other. -/
theorem exists_isotopy_seams (hD : D ⊆ M.curves) (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ)
    (he : φ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles)
    (hT : ∀ k, ∃ l, ψ '' segment ℝ (-Complex.I) (corner k) =
      φ '' segment ℝ (-Complex.I) (corner l)) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
      (∀ x ∉ φ '' openHoledDisc 2 pantsHoles, (h : S ≃ₜ S) x = x) ∧
      ∃ π : Equiv.Perm (Fin 3), ∀ k, (h : S ≃ₜ S) '' (ψ '' edge k) = φ '' edge (π k) := by
  have := X.t2Space
  obtain ⟨g, g', hg, -, hgm, -, hgi, -, hgφ, hgo⟩ :=
    FurtherTheory.LegoGraph.exists_chartTransition hφ hψ he
  have hO : openHoledDisc 2 pantsHoles ∪ range corner ⊆ holedDisc 2 pantsHoles :=
    union_subset (openHoledDisc_subset 2 _) (range_subset_iff.2 fun k =>
      leg_subset_holedDisc k (right_mem_segment ℝ _ _))
  have hcO : ∀ k, corner k ∉ openHoledDisc 2 pantsHoles := fun k h =>
    (PantsModel.vertices_subset (corner_mem_vertices k)).2 (PantsModel.inner_eq ▸ h)
  have hleg : ∀ k, segment ℝ (-Complex.I) (corner k) ⊆ lowerPants ∪ {corner k} := fun k =>
    isTripod_segment.subset _ (corner_mem_vertices k)
  have hcl : ∀ k, IsClosed (segment ℝ (-Complex.I) (corner k)) := fun k =>
    (isTripod_segment.isArc _ (corner_mem_vertices k)).isClosed
  -- the change of charts carries each leg to a leg
  have hgl : ∀ k, ∃ l, MapsTo g (segment ℝ (-Complex.I) (corner k))
      (segment ℝ (-Complex.I) (corner l)) := by
    intro k
    obtain ⟨l, hl⟩ := hT k
    refine ⟨l, fun z hz => ?_⟩
    have hcl' := (hg.mono (leg_subset_holedDisc k)).preimage_isClosed_of_isClosed (hcl k) (hcl l)
    refine (closure_minimal (s := openSegment ℝ (-Complex.I) (corner k)) (fun z hz => ?_) hcl'
      (segment_subset_closure_openSegment hz)).2
    have hz' := openSegment_subset_segment ℝ _ _ hz
    have hzK := leg_subset_holedDisc k hz'
    have hzO : z ∈ openHoledDisc 2 pantsHoles := by
      refine ((hleg k hz').resolve_right fun e => hcO k ?_).1
      have e' : -Complex.I = corner k := right_mem_openSegment_iff.1 (mem_singleton_iff.1 e ▸ hz)
      rw [← e']
      exact ((hleg k (left_mem_segment ℝ _ _)).resolve_right
        (isTripod_segment.isArc _ (corner_mem_vertices k)).ne).1
    obtain ⟨w, hw, hwz⟩ : φ (g z) ∈ φ '' segment ℝ (-Complex.I) (corner l) := by
      rw [← hl, show φ (g z) = ψ z from hgφ hzK]
      exact mem_image_of_mem ψ hz'
    have hgz := (hgo z hzK).2 hzO
    have hwO := mem_open_of_apply_mem hφ (leg_subset_holedDisc l hw)
      (hwz ▸ mem_image_of_mem φ hgz)
    exact ⟨hz', by rwa [mem_preimage, ← hφ.2.1 hwO hgz hwz]⟩
  choose π hπ using hgl
  have hgv : ∀ k, g (corner k) = corner (π k) := fun k =>
    (hleg _ (hπ k (right_mem_segment ℝ _ _))).resolve_left fun h =>
      hcO k ((hgo _ (hO (Or.inr (mem_range_self k)))).1 h.1)
  have hπi : Function.Injective π := fun k l e => PantsParity.corner_injective <|
    hgi.injOn (hO (Or.inr (mem_range_self k))) (hO (Or.inr (mem_range_self l))) (by
      rw [hgv, hgv, e])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi)
  obtain ⟨u, w, hu, hw, huw⟩ := exists_image_edge_of_tripod (π := σ) (hg.mono hO)
    (hgi.injOn.mono hO) (fun z hz => (hgo z (openHoledDisc_subset 2 _ hz)).2 hz) hgv
    fun k z hz => mem_iUnion.2 ⟨_, hπ k hz⟩
  obtain ⟨a, ha, ha0, ha1⟩ := exists_pushHomeo hD hψ (isotopicThrough_of_forall_notMem hu)
  obtain ⟨b, hb, hb0, hb1⟩ := exists_pushHomeo hD hφ (isotopicThrough_of_forall_notMem hw)
  refine ⟨b * a, hb.mul_one ha, fun x hx => ?_, σ, fun k => ?_⟩
  · exact (congrArg (b : S ≃ₜ S) (ha0 x (he ▸ hx))).trans (hb0 x hx)
  · rw [← huw k, image_image, image_image, image_image, image_image]
    refine image_congr fun z hz => ?_
    have hz' := triangle_subset_holedDisc (edge_subset k hz)
    have huz := (isModelMap_of_forall_notMem hu).bijOn.mapsTo hz'
    calc (b : S ≃ₜ S) ((a : S ≃ₜ S) (ψ z)) = (b : S ≃ₜ S) (φ (g (u z))) := by
          rw [ha1 z hz']
          exact congrArg (b : S ≃ₜ S) (hgφ huz).symm
      _ = φ (w (g (u z))) := hb1 _ (hgm huz)

/-- **The seams determine the tripod.**  An isotopy in one pair of pants of a standard marking
carries the tripod of one standard chart to that of another. -/
theorem exists_isotopy_legs (hφ : M.IsStandardChart φ) (hψ : M.IsStandardChart ψ)
    (he : φ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
      (∀ x ∉ φ '' openHoledDisc 2 pantsHoles, (h : S ≃ₜ S) x = x) ∧
      ∃ π : Equiv.Perm (Fin 3), ∀ k, (h : S ≃ₜ S) '' (φ '' segment ℝ (-Complex.I) (corner k)) =
        ψ '' segment ℝ (-Complex.I) (corner (π k)) := by
  have := X.t2Space
  obtain ⟨g, j, hg, hgi, hgφ, hgO, hgp, hgc, hge⟩ :=
    FurtherTheory.DistinguishedCircle.exists_cyclic_change hφ hψ he.symm
  have hgt := FurtherTheory.DistinguishedCircle.mapsTo_triangle hgp fun k =>
    ⟨k + j, (hge k).subset⟩
  have hcv := corner_mem_vertices
  have hleg := leg_subset_holedDisc
  have hinv : ∀ k, Function.invFunOn g (holedDisc 2 pantsHoles) (corner (k + j)) = corner k :=
    fun k => hgc k ▸ hgi.leftInvOn_invFunOn (hleg k (right_mem_segment ℝ _ _))
  have hvert : ∀ p ∈ vertices 2 pantsHoles, ∃ k, corner (k + j) = p := fun p hp => by
    obtain ⟨m, rfl⟩ : p ∈ range corner := PantsParity.range_corner ▸ hp
    exact ⟨m - j, by rw [sub_add_cancel]⟩
  have hL : IsTripod (fun p => g '' segment ℝ (-Complex.I)
      (Function.invFunOn g (holedDisc 2 pantsHoles) p)) (g (-Complex.I)) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · obtain ⟨k, rfl⟩ := hvert p hp
      rw [hinv, ← hgc]
      exact (isTripod_segment.isArc _ (hcv k)).image (hg.mono (hleg k)) (hgi.mono (hleg k))
    · obtain ⟨k, rfl⟩ := hvert p hp
      rw [hinv]
      rintro _ ⟨z, hz, rfl⟩
      rcases isTripod_segment.subset _ (hcv k) hz with h | rfl
      · have him := (triangle_eq ▸ hgt (segment_subset_triangle (hcv k) hz) :
          g z ∈ Markings.triangle).1
        exact Or.inl ⟨hgO.mapsTo h.1, lt_of_le_of_lt him (by norm_num)⟩
      · exact Or.inr (hgc k)
    · obtain ⟨k, rfl⟩ := hvert p hp
      obtain ⟨l, rfl⟩ := hvert q hq
      rw [hinv, hinv, ← hgi.image_inter (hleg k) (hleg l), isTripod_segment.inter_eq _ (hcv k) _
        (hcv l) fun e => hne (by rw [← hgc, e, hgc]), image_singleton]
  obtain ⟨u, hu, hu'⟩ := exists_homeomorph_tripod isTripod_segment hL
  obtain ⟨a, ha, ha0, ha1⟩ :=
    exists_pushHomeo Subset.rfl hφ.1 (isotopicThrough_of_forall_notMem hu)
  refine ⟨a, ha, ha0, Equiv.subRight j, fun k => ?_⟩
  rw [image_image, image_congr fun z hz => ha1 z (hleg k hz), ← image_image φ u, hu' _ (hcv k),
    Equiv.subRight_apply]
  have h := hinv (k - j)
  rw [sub_add_cancel] at h
  rw [h, image_image]
  exact image_congr fun z hz => hgφ (hleg _ hz)

end FurtherNotions.LegoGraph
