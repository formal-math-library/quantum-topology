/-
The chain map of cutting plain segments of a drawn diagram into pieces.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionSupport

/-!
# The map of a subdivision of a diagram

Cutting plain segments of an uncoloured diagram into pieces, the crossings possibly renumbered,
subdivides every resolution.  The straight foams of these subdivisions are traces of the isotopy
that does not move and commute with the foams of the steps, so with the signs of reordering the
factors they form the map of that isotopy.

## Main results

* `FloerLinks.IsSegmentSubdivision.carriesDiagram`: the constant isotopy carries the diagram
  onto its subdivision.
* `FloerLinks.exists_isTracingMap_subdivision`: the chain map.
-/

open GlFoam FoamCat Set
open AffineMap (lineMap lineMap_injective lineMap_apply_module')

noncomputable section

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace IsSegmentSubdivision

variable {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : IsSegmentSubdivision D D' p σ)

include h

/-- The pieces of a segment cover it. -/
theorem exists_piece_mem {a : Fin D.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail a) (D.head a)) :
    ∃ f, p f = a ∧ x ∈ segment ℝ (D'.tail f) (D'.head f) := by
  obtain ⟨f₀, h₀, h₀'⟩ := h.exists_first a
  have hp : ∀ f : {f // p f = a}, ∃ s t : ℝ, s < t ∧
      D'.tail f.1 = lineMap (D.tail a) (D.head a) s ∧
      D'.head f.1 = lineMap (D.tail a) (D.head a) t := by
    rintro ⟨f, rfl⟩
    obtain ⟨s, t, -, hst, -, es, et⟩ := h.exists_params f
    exact ⟨s, t, hst, es, et⟩
  have hnext : ∀ f : {f // p f = a}, D'.head f.1 ≠ D.head a →
      ∃ g : {f // p f = a}, D'.tail g.1 = D'.head f.1 := by
    rintro ⟨f, rfl⟩ hne
    obtain ⟨g, hg, hfg⟩ := h.exists_follows_of_ne hne
    exact ⟨⟨g, hg⟩, hfg⟩
  obtain ⟨⟨f, hf⟩, hxf⟩ := exists_mem_segment_piece (D.tail_ne_head a)
    (fun f : {f // p f = a} => D'.tail f.1) (fun f => D'.head f.1) hp ⟨⟨f₀, h₀⟩, h₀'⟩ hnext hx
  exact ⟨f, hf, hxf⟩

/-- The isotopy that does not move carries a diagram onto its subdivision. -/
theorem carriesDiagram : CarriesDiagram D D' PlaneIsotopy.refl σ := by
  refine ⟨fun c => ?_, h.positive_iff, ?_, fun e e' _ he' s t s' t' hs ht hs' ht' h₁ h₂ hst => ?_⟩
  · obtain ⟨-, h1, h2⟩ := h.over c
    obtain ⟨-, h3, h4⟩ := h.under c
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · show id '' plainSupport D = plainSupport D'
    rw [image_id]
    refine Subset.antisymm (iUnion₂_subset fun a ha x hx => ?_) (iUnion₂_subset fun e he => ?_)
    · obtain ⟨f, rfl, hxf⟩ := h.exists_piece_mem hx
      exact mem_iUnion₂.2 ⟨f, (h.isPlain_iff f).2 ha, hxf⟩
    · exact (h.segment_subset e).trans (subset_biUnion_of_mem
        (u := fun a => segment ℝ (D.tail a) (D.head a))
        (show p e ∈ {a | D.IsPlain a} from (h.isPlain_iff e).1 he))
  · change lineMap (D.tail e) (D.head e) s = lineMap (D'.tail e') (D'.head e') s' at h₁
    change lineMap (D.tail e) (D.head e) t = lineMap (D'.tail e') (D'.head e') t' at h₂
    obtain ⟨a, b, ha, hab, hb, ea, eb⟩ := h.exists_params e'
    have hline : ∀ u, lineMap (D'.tail e') (D'.head e') u =
        lineMap (D.tail (p e')) (D.head (p e')) (a + u * (b - a)) := fun u => by
      simp only [ea, eb, lineMap_apply_module']
      module
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨add_nonneg ha (mul_nonneg hu.1 (sub_nonneg.2 hab.le)), by nlinarith [hu.2]⟩
    rw [hline] at h₁ h₂
    obtain rfl : e = p e' := eq_of_lineMap_eq_lineMap ((h.isPlain_iff e').1 he') hs ht
      (hmem s' hs') (hmem t' ht') hst h₁ h₂
    have hinj := lineMap_injective ℝ (D.tail_ne_head (p e'))
    nlinarith [hinj h₁, hinj h₂]

/-- The nodes in the quadrilateral of a crossing are kept. -/
theorem node_eq (c : Fin D.numCrossings) : D'.node (σ c) = D.node c := by
  obtain ⟨-, h1, h2⟩ := h.parent_strand (c, true)
  obtain ⟨-, h3, h4⟩ := h.parent_strand (c, false)
  simp only [Prod.map, id, DrawnDiagram.strand, cond_true, cond_false] at h1 h2 h3 h4
  unfold DrawnDiagram.node
  rw [h1, h2, h3, h4]

omit h in
/-- The piece of `D` on which a piece of `D'` lies. -/
def parentPiece (p : Fin D'.numEdges → Fin D.numEdges)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : D'.Piece → D.Piece :=
  Sum.elim (fun e => .inl (p e)) fun x => .inr (σ.symm x.1, x.2)

/-- The ends of a piece on the piece below it. -/
theorem pieceEnds (y : D'.Piece) :
    D'.pieceTail y ∈ segment ℝ (D.pieceTail (parentPiece p σ y))
        (D.pieceHead (parentPiece p σ y)) ∧
      D'.pieceHead y ∈ segment ℝ (D.pieceTail (parentPiece p σ y))
        (D.pieceHead (parentPiece p σ y)) ∧
      ∃ t : ℝ, 0 < t ∧ D'.pieceHead y - D'.pieceTail y =
        t • (D.pieceHead (parentPiece p σ y) - D.pieceTail (parentPiece p σ y)) := by
  rcases y with e | ⟨c, i⟩
  · exact ⟨h.tail_mem e, h.head_mem e, h.forward e⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    have hT : D'.pieceTail (.inr (σ c, i)) = D.pieceTail (parentPiece p σ (.inr (σ c, i))) := by
      simp [parentPiece, DrawnDiagram.pieceTail, h.node_eq]
    have hH : D'.pieceHead (.inr (σ c, i)) = D.pieceHead (parentPiece p σ (.inr (σ c, i))) := by
      simp [parentPiece, DrawnDiagram.pieceHead, h.node_eq]
    rw [hT, hH]
    exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, 1, one_pos, (one_smul ℝ _).symm⟩

variable (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)

omit h in
/-- The corresponding choice of resolutions. -/
abbrev subdividedState (h : IsSegmentSubdivision D D' p σ) (r : D.State) : D'.State :=
  h.codeMatch.stateEquiv hD hD' r

/-- A piece is as thick as the piece below it. -/
theorem pieceThickness_parentPiece (r : D.State) (y : D'.Piece) :
    D'.pieceThickness (subdividedState hD hD' h r) y =
      D.pieceThickness r (parentPiece p σ y) := by
  classical
  rcases y with e | ⟨c, i⟩
  · simp only [parentPiece, DrawnDiagram.pieceThickness, Sum.elim_inl, hD (p e), hD' e,
      h.isPlain_iff e]
  · obtain ⟨c, rfl⟩ := σ.surjective c
    rw [DrawnDiagram.pieceThickness_inr_of_one _ hD',
      show parentPiece p σ (.inr (σ c, i)) = .inr (c, i) by simp [parentPiece],
      DrawnDiagram.pieceThickness_inr_of_one _ hD]
    exact congrArg (fun v => ladderLabel 1 1 v i) (h.codeMatch.val_stateEquiv hD hD' r c)

/-- Every segment of a subdivided resolution lies on one of the resolution. -/
theorem exists_parent (r : D.State)
    (i : Fin (D'.resolution (subdividedState hD hD' h r)).numEdges) :
    ∃ j, D.pieceAt r j = parentPiece p σ (D'.pieceAt (subdividedState hD hD' h r) i) :=
  D.exists_pieceAt (h.pieceThickness_parentPiece hD hD' r _ ▸ D'.pieceThickness_pieceAt _ i)

omit h in
/-- The segment of the resolution under a segment of the subdivided one. -/
def parentEdge (h : IsSegmentSubdivision D D' p σ) (r : D.State)
    (i : Fin (D'.resolution (subdividedState hD hD' h r)).numEdges) :
    Fin (D.resolution r).numEdges :=
  (exists_parent h hD hD' r i).choose

/-- A piece over a segment of the resolution is a segment of the subdivided one. -/
theorem exists_child (r : D.State) {j : Fin (D.resolution r).numEdges} {y : D'.Piece}
    (hy : parentPiece p σ y = D.pieceAt r j) :
    ∃ i, parentEdge hD hD' h r i = j ∧ D'.pieceAt (subdividedState hD hD' h r) i = y := by
  obtain ⟨i, hi⟩ := D'.exists_pieceAt (r := subdividedState hD hD' h r) (x := y) (by
    rw [h.pieceThickness_parentPiece hD hD', hy]
    exact D.pieceThickness_pieceAt r j)
  refine ⟨i, D.pieceAt_injective r ?_, hi⟩
  show D.pieceAt r (exists_parent h hD hD' r i).choose = _
  rw [(exists_parent h hD hD' r i).choose_spec, hi, hy]

/-- The resolutions of the subdivision subdivide those of the diagram. -/
theorem isSubdivision_resolution (r : D.State) :
    IsSubdivision (D.resolution r) (D'.resolution (subdividedState hD hD' h r))
      (parentEdge hD hD' h r) where
  tail_mem i := by
    have hs := (exists_parent h hD hD' r i).choose_spec
    show D'.pieceTail _ ∈ segment ℝ (D.pieceTail (D.pieceAt r _)) (D.pieceHead (D.pieceAt r _))
    rw [parentEdge, hs]
    exact (h.pieceEnds _).1
  head_mem i := by
    have hs := (exists_parent h hD hD' r i).choose_spec
    show D'.pieceHead _ ∈ segment ℝ (D.pieceTail (D.pieceAt r _)) (D.pieceHead (D.pieceAt r _))
    rw [parentEdge, hs]
    exact (h.pieceEnds _).2.1
  forward i := by
    have hs := (exists_parent h hD hD' r i).choose_spec
    show ∃ t : ℝ, 0 < t ∧ D'.pieceHead _ - D'.pieceTail _ =
      t • (D.pieceHead (D.pieceAt r _) - D.pieceTail (D.pieceAt r _))
    rw [parentEdge, hs]
    exact (h.pieceEnds _).2.2
  thickness_eq i := by
    show D'.pieceThickness _ _ = D.pieceThickness r (D.pieceAt r _)
    rw [parentEdge, (exists_parent h hD hD' r i).choose_spec]
    exact h.pieceThickness_parentPiece hD hD' r _
  exists_first j := by
    obtain ⟨y, hy, hy'⟩ : ∃ y, parentPiece p σ y = D.pieceAt r j ∧
        D'.pieceTail y = D.pieceTail (D.pieceAt r j) := by
      rcases D.pieceAt r j with a | ⟨c, i⟩
      · obtain ⟨e, he, he'⟩ := h.exists_first a
        exact ⟨.inl e, by simp [parentPiece, he], he'⟩
      · exact ⟨.inr (σ c, i), by simp [parentPiece],
          by simp [DrawnDiagram.pieceTail, h.node_eq]⟩
    obtain ⟨i, hi, hi'⟩ := h.exists_child hD hD' r hy
    exact ⟨i, hi, (congrArg _ hi').trans hy'⟩
  exists_last j := by
    obtain ⟨y, hy, hy'⟩ : ∃ y, parentPiece p σ y = D.pieceAt r j ∧
        D'.pieceHead y = D.pieceHead (D.pieceAt r j) := by
      rcases D.pieceAt r j with a | ⟨c, i⟩
      · obtain ⟨e, he, he'⟩ := h.exists_last a
        exact ⟨.inl e, by simp [parentPiece, he], he'⟩
      · exact ⟨.inr (σ c, i), by simp [parentPiece],
          by simp [DrawnDiagram.pieceHead, h.node_eq]⟩
    obtain ⟨i, hi, hi'⟩ := h.exists_child hD hD' r hy
    exact ⟨i, hi, (congrArg _ hi').trans hy'⟩

/-- The straight foam to a subdivided resolution is a trace of the constant isotopy. -/
theorem isTraceFoam_subdivision (r : D.State) :
    IsTraceFoam PlaneIsotopy.refl (h.isSubdivision_resolution hD hD' r).downFoam := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [FloerLinks.foamSupport_downFoam]
  ext ⟨x, z⟩
  exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩

/-- The sign of the matched state is that of reordering the factors. -/
theorem stateSign_codeMatch (r : D.State) :
    h.codeMatch.stateSign r = renumberSign (D' := D') σ r := by
  classical
  unfold DrawnDiagram.CodeMatch.stateSign renumberSign
  congr 3
  rw [DrawnDiagram.CodeMatch.inversionSum, ← Fintype.sum_prod_type', Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rfl

end IsSegmentSubdivision

variable {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- **Subdivision.**  A diagram and its subdivision have the map of the isotopy that does not
move. -/
theorem exists_isTracingMap_subdivision (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (h : IsSegmentSubdivision D D' p σ) (N : ℕ) :
    ∃ F : GradedChainMap N D D' 0, IsTracingMap PlaneIsotopy.refl σ F := by
  classical
  let m := h.codeMatch
  let φ := fun r : D.State =>
    (h.isSubdivision_resolution hD hD' r).stateSpaceEquiv (N := N) (k := ℤ)
  have hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (hs : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ (D'.stepFoam ((m.isStepAt_iff hD hD' c r r').2 hs))).comp
          (φ r).toLinearMap =
        (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ (D.stepFoam hs)) := fun c r r' hs =>
    foamMap_stepFoam_comm hD N (h.isSubdivision_resolution hD hD' r)
      (h.isSubdivision_resolution hD hD' r') (h.node_eq c) (h.positive_iff c) hs _
  let e := fun i => m.chainEquiv hD hD' φ i
  let F : GradedChainMap N D D' 0 :=
    { toFun := fun i => (e i).toLinearMap
      comm := fun i i' => LinearMap.ext fun x => m.differential_chainEquiv hD hD' hstep i i' x
      shifts := fun i j x hx => by
        rw [add_zero, ← m.map_chainPart hD hD' (φ := φ) (fun r j => ?_) i j]
        · exact Submodule.mem_map_of_mem hx
        · refine Submodule.ext fun y => ⟨?_, fun hy => ⟨(φ r).symm y, ?_, (φ r).apply_symm_apply y⟩⟩
          · rintro ⟨z, hz, rfl⟩
            exact ((h.isSubdivision_resolution hD hD' r).stateSpaceEquiv_mem_part_iff z j).2 hz
          · exact ((h.isSubdivision_resolution hD hD' r).stateSpaceEquiv_mem_part_iff _ j).1
              (by rwa [(φ r).apply_symm_apply]) }
  refine ⟨F, hD, hD', h.carriesDiagram, fun r r' => ⟨fun ⟨c, hc⟩ => ?_, fun hr => ?_⟩⟩
  · unfold GradedChainMap.component
    split_ifs with hdeg
    · refine LinearMap.ext fun x => ?_
      obtain ⟨s, hs⟩ := (m.degreeEquiv hD hD' (D.stateDegree r)).surjective ⟨r', hdeg⟩
      have h1 : r' = IsSegmentSubdivision.subdividedState hD hD' h s.1 :=
        (congrArg Subtype.val hs).symm
      subst h1
      simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
        LinearMap.zero_apply]
      refine (m.chainEquiv_apply hD hD' φ _ _ s).trans ?_
      rw [Pi.single_eq_of_ne, map_zero, smul_zero]
      intro hsr
      refine hc ?_
      rw [show s.1 = r from congrArg Subtype.val hsr]
      exact (m.val_stateEquiv hD hD' r c).symm
    · rfl
  · obtain rfl : r' = IsSegmentSubdivision.subdividedState hD hD' h r := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      exact Fin.ext ((hr c).symm.trans (m.val_stateEquiv hD hD' r c).symm)
    refine ⟨(h.isSubdivision_resolution hD hD' r).downFoam, h.isTraceFoam_subdivision hD hD' r, ?_⟩
    rw [GradedChainMap.component, dif_pos (m.stateDegree_eq hD hD' r),
      ← h.stateSign_codeMatch]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
      LinearMap.smul_apply]
    refine (m.chainEquiv_apply hD hD' φ _ _ ⟨r, rfl⟩).trans ?_
    rw [Pi.single_eq_same]
    rfl

end FloerLinks
