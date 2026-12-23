/-
Flat maps are given by the shape of their pieces and compose by stacking.
-/
import Canon.Lemmas.FloerLinks.FlatMap.PieceInvariance
import Canon.Lemmas.FloerLinks.Locality.Webs
import Canon.Lemmas.FloerLinks.TangleMaps.Composite

/-!
# Flat maps and their pieces

When all crossings lie outside the disc the thick segments of every resolution stay off it.  So
flat maps whose pieces are homeomorphic, fixing the rim and the two planes, are equal, and a
composite of flat maps is the flat map of the stacked piece.

## Main definitions

* `FloerLinks.FlatMap.rimPoints`: where a diagram leaves the disc.

## Main results

* `FloerLinks.FlatMap.inter_eq_empty_of_thick`: thick segments stay off the disc.
* `FloerLinks.FlatMap.component_eq_of_relHomeomorph`,
  `FloerLinks.FlatMap.toFun_eq_of_relHomeomorph`: **flat maps of one shape are equal**.
* `FloerLinks.FlatMap.support_stackTerm`: the points of a stack of pieces.
* `FloerLinks.FlatMap.isFlatMap_compose`: **composites of flat maps are flat maps**.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m N : ℕ} {d d' : ℤ} {T T' S : LocalTerm N}

/-- **Thick segments of the resolutions stay off a disc without crossings.** -/
theorem inter_eq_empty_of_thick (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State)
    (i : Fin (D.resolution r).numEdges) (hi : (D.resolution r).thickness i ≠ 1) :
    segment ℝ ((D.resolution r).tail i) ((D.resolution r).head i) ∩ U = ∅ := by
  have hne := D.pieceThickness_pieceAt r i
  change D.pieceThickness r (D.pieceAt r i) ≠ 1 at hi
  change segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) ∩ U = ∅
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · exact absurd (by simp [DrawnDiagram.pieceThickness, D.isPlain_of_present r hne, hDu e]) hi
  · obtain ⟨h₁, h₂⟩ : 4 ≤ ladderSource k ∧ 4 ≤ ladderTarget k := by
      rw [pieceThickness_ladder hDu] at hi
      fin_cases k <;> simp_all [ladderLabel, ladderSource, ladderTarget]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    exact notMem_of_mem_interior hU hint (hD.2.2.1 c (c.isLt.trans_eq hm))
      ((convex_convexHull ℝ _).interior.segment_subset (node_mem_interior c h₁)
        (node_mem_interior c h₂) hq.1) hq.2

/-- The closure of the points of a diagram outside the disc. -/
def rimPoints (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure (diagramSupport D \ U)

/-- It misses the interior. -/
theorem rimPoints_subset : rimPoints D U ⊆ (interior U)ᶜ :=
  closure_minimal (fun _ hx hi => hx.2 (interior_subset hi)) isOpen_interior.isClosed_compl

/-- It is kept where the diagrams agree outside. -/
theorem rimPoints_congr (h : AgreeOutside D D' U m) : rimPoints D U = rimPoints D' U := by
  have sub : ∀ {E E' : DrawnDiagram}, AgreeOutside E E' U m →
      diagramSupport E \ U ⊆ diagramSupport E' \ U := fun {E E'} h q ⟨hq, hqU⟩ => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hq
    obtain ⟨e', -, ht, hh⟩ := h.exists_not_inDisc
      fun hin : InDisc E U e => hqU (h.1.convex.segment_subset hin.1 hin.2 he)
    exact ⟨mem_iUnion.2 ⟨e', by rwa [← ht, ← hh]⟩, hqU⟩
  exact congrArg closure (subset_antisymm (sub h) (sub h.symm))

/-- In the disc a resolution leaves where the diagram does. -/
theorem mem_rimPoints_of_resolution (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State) {q : ℝ × ℝ} (hq : q ∈ U)
    (hqr : q ∈ closure (webSupport (D.resolution r) \ U)) : q ∈ rimPoints D U := by
  have hcorn : ∀ c : Fin D.numCrossings, convexHull ℝ (corners D c) ∩ interior U = ∅ :=
    fun c => hD.2.2.1 c (c.isLt.trans_eq hm)
  rw [webSupport, iUnion_sdiff, closure_iUnion_of_finite] at hqr
  obtain ⟨i, hi⟩ := mem_iUnion.1 hqr
  change q ∈ closure (segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) \ U) at hi
  rcases h : D.pieceAt r i with e | ⟨c, j⟩ <;> rw [h] at hi
  · exact closure_mono (s := segment ℝ (D.tail e) (D.head e) \ U)
      (sdiff_subset_sdiff_left fun x hx => mem_iUnion.2 ⟨e, hx⟩) hi
  have hseg : q ∈ segment ℝ (D.pieceTail (.inr (c, j))) (D.pieceHead (.inr (c, j))) :=
    closure_minimal sdiff_subset (by rw [← convexHull_pair]; exact
      ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)) hi
  obtain ⟨k, rfl⟩ : ∃ k, D.node c k = q := by
    rw [← insert_endpoints_openSegment] at hseg
    rcases hseg with rfl | rfl | hseg
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, absurd hq (openSegment_piece_notMem hU hint hcorn c j hseg)]
  obtain ⟨g, hg, he⟩ := exists_strand_of_corner c
    (lt_of_not_ge fun h => node_notMem hU hint hcorn c h hq)
  have hsub : openSegment ℝ (D.tail g) (D.head g) ⊆ diagramSupport D \ U := fun x hx =>
    ⟨mem_iUnion.2 ⟨g, openSegment_subset_segment ℝ _ _ hx⟩,
      openSegment_strand_notMem hU hint hcorn c hg hx⟩
  refine closure_mono hsub ?_
  rw [closure_openSegment]
  rcases he with he | he <;> rw [he]
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- Two states that make the same choices at all crossings of the second diagram are one. -/
theorem state_eq_of_sameOuter (hm : D'.numCrossings = m) (hle : m ≤ D.numCrossings) {r : D.State}
    {r' s' : D'.State} (h : SameOuter D D' m r r') (h' : SameOuter D D' m r s') : r' = s' :=
  funext fun c => Fin.ext <| by
    have hc : (c : ℕ) < m := c.isLt.trans_eq hm
    exact (h ⟨c, hc.trans_le hle⟩ c rfl hc).symm.trans (h' ⟨c, hc.trans_le hle⟩ c rfl hc)

/-- **Flat maps of one shape have the same components.** -/
theorem component_eq_of_relHomeomorph {F : GradedChainMap N D D' d} {G : GradedChainMap N D D' d'}
    {f g : Trace.Space → Trace.Space} (hF : IsFlatMap U T F) (hG : IsFlatMap U T' G)
    (hf : IsRelHomeomorph (pieceRim (rimPoints D U)) T.support T'.support f g) (r : D.State)
    (r' : D'.State) :
    F.component r r' = G.component r r' := by
  obtain ⟨m, hA, hm, hm', -, hd, hone, hFc⟩ := hF
  obtain ⟨m₂, -, hm₂, -, -, hd₂, hone₂, hGc⟩ := hG
  obtain rfl : m₂ = m := hm₂.symm.trans hm
  by_cases h : SameOuter D D' m₂ r r'
  · obtain ⟨W, hW, e⟩ := (hFc r r').2 h
    obtain ⟨W', hW', e'⟩ := (hGc r r').2 h
    obtain ⟨hU, hUc, hint, hDu, -, hfit, -⟩ := id hA
    rw [e, e']
    exact foamMap_eq_of_relHomeomorph hU hUc.isClosed hW hW'
      (Locality.isArcEnd_resolution hU hint hfit hm r)
      (inter_eq_empty_of_thick hU.convex hint hDu hfit hm r) hone hone₂ hd hd₂
      ⟨hf.continuousOn, hf.continuousOn', hf.mapsTo, hf.mapsTo', hf.leftInvOn, hf.rightInvOn,
        fun x hx => hf.fixes ⟨hx.1, hx.2.imp_left (mem_rimPoints_of_resolution hU hint hfit hm r
          (fst_mem_of_mem_support hU.convex hW hx.1))⟩,
        fun x hx => hf.fixes' ⟨hx.1, hx.2.imp_left (mem_rimPoints_of_resolution hU hint hfit hm r
          (fst_mem_of_mem_support hU.convex hW' hx.1))⟩⟩
  · rw [(hFc r r').1 h, (hGc r r').1 h]

/-- **Flat maps of one shape are equal**, degree by degree. -/
theorem toFun_eq_of_relHomeomorph {F : GradedChainMap N D D' d} {G : GradedChainMap N D D' d'}
    {f g : Trace.Space → Trace.Space} (hF : IsFlatMap U T F) (hG : IsFlatMap U T' G)
    (hf : IsRelHomeomorph (pieceRim (rimPoints D U)) T.support T'.support f g) (i : ℤ) :
    F.toFun i = G.toFun i :=
  Sweep.component_ext (component_eq_of_relHomeomorph hF hG hf) i

/-- The points of a stack of pieces: the two sets of points squeezed into the halves. -/
theorem support_stackTerm (T S : LocalTerm N) :
    (stackTerm T S).support = lowerHalf '' T.support ∪ upperHalf '' S.support := by
  simp only [LocalTerm.support, stackTerm, LocalTerm.pieces, biUnion_union, biUnion_image,
    image_iUnion₂, range_comp', ← lowerHalfMap_apply, ← upperHalfMap_apply,
    ← AffineMap.image_convexHull]

/-- **A composite of flat maps is the flat map of the stacked piece**, if the middle diagram has
no points on the rim but those below. -/
theorem isFlatMap_compose {F : GradedChainMap N D D' d} {G : GradedChainMap N D' D'' d'}
    (hF : IsFlatMap U T F) (hG : IsFlatMap U S G) (hrim : TangleMaps.SharesRim D D' U) :
    IsFlatMap U (stackTerm T S) (FoamKom.compose F G) := by
  classical
  obtain ⟨m, hA, hm, hm', hc, hd, hone, hFc⟩ := hF
  obtain ⟨m₂, hA', hm₂, hm'', hc', hd₂, hone₂, hGc⟩ := hG
  obtain rfl : m₂ = m := hm₂.symm.trans hm'
  obtain ⟨-, -, -, hDu, hD'u, hfit, -⟩ := id hA
  refine ⟨m₂, hA.trans hA', hm, hm'', ?_, ?_, ?_, fun r r'' => ?_⟩
  · rw [stackTerm_coeff, hc, hc', one_mul]
  · simp [stackTerm, LocalTerm.dots] at hd hd₂ ⊢
    simp [hd, hd₂]
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hone p hp, hone₂ p hp]
  have hmid := TangleMaps.sameOuter_middleState (D' := D') hDu hD'u hfit.1 r
    (Fin.elim0 : Fin 0 → Fin 2)
  set r' := TangleMaps.middleState (D' := D') hDu hD'u hfit.1 r (Fin.elim0 : Fin 0 → Fin 2)
  have hcomp : (FoamKom.compose F G).component r r'' =
      ∑ s : D'.State, (G.component s r'').comp (F.component r s) :=
    congrFun₂ (Sweep.component_of_comp F G (FoamKom.compose F G) fun _ => rfl) r r''
  rw [hcomp, Finset.sum_eq_single r' (fun s _ hs => by
    rw [(hFc r s).1 fun h => hs (state_eq_of_sameOuter hm₂ hm.ge h hmid), LinearMap.comp_zero])
    fun h => absurd (Finset.mem_univ r') h]
  refine ⟨fun hno => ?_, fun h => ?_⟩
  · rw [(hGc r' r'').1 fun h => hno (TangleMaps.sameOuter_trans hm₂.ge hmid h),
      LinearMap.zero_comp]
  · obtain ⟨W, hW, e⟩ := (hFc r r').2 hmid
    obtain ⟨V, hV, e'⟩ := (hGc r' r'').2
      (TangleMaps.sameOuter_trans hm.ge (TangleMaps.sameOuter_symm hmid) h)
    have inner : ∀ {R : LocalTerm N}, R.dots = [] → HasInnerDots R := fun hR a ha => by
      simp [hR] at ha
    refine ⟨W.stack V, isRealizedBy_stack hW hV (inner hd) (inner hd₂)
      (TangleMaps.resolution_sdiff_interior_subset hA hrim r r' hmid)
      (TangleMaps.resolution_sdiff_subset hA r r' hmid), ?_⟩
    rw [e, e', foamMap_stack]

end FloerLinks.FlatMap
