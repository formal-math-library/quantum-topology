/-
Diagrams cut at the rim of a round disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing
import Canon.Lemmas.FloerLinks.SameLink.Cut
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Windows by cutting at the rim

When the rim of a round disc meets no end and no crossing of a diagram, cutting the segments where
they meet it gives a diagram with each piece in the disc or outside, one that reaches the rim only
at ends.  Two such diagrams with the same segments, apart from those with both ends in the open
disc, and the same crossings outside become, cut and renumbered, diagrams that agree outside.

## Main definitions

* `FloerLinks.Sweep.IsRimClear`: the rim meets no end and no crossing.
* `FloerLinks.Sweep.rimCuts`: the parameters of the points on the rim, and the ends.
* `FloerLinks.Sweep.IsWindowPair`: two diagrams that differ only in the disc.

## Main results

* `FloerLinks.Sweep.IsRimClear.touchesRimAtEnds`: the cut diagram reaches the rim at ends only.
* `FloerLinks.Sweep.IsWindowPair.exists_renumber`: cut and renumbered they agree outside.
-/

open Set GlFoam FoamCat
open FloerLinks.SameLink FloerLinks.MorseFlat

noncomputable section

namespace FloerLinks.Sweep

variable {D D' : DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}

/-- The rim meets no end of a segment, and each crossing is inside the disc or outside it. -/
structure IsRimClear (D : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) : Prop where
  /-- The disc is one. -/
  radius_pos : 0 < ρ
  /-- No segment starts on the rim. -/
  tail : ∀ e, discFun o ρ (D.tail e) ≠ 0
  /-- The corners of a crossing are inside, or its quadrilateral is outside. -/
  crossing : ∀ c, (∀ z ∈ corners D c, discFun o ρ z < 0) ∨
    Disjoint (convexHull ℝ (corners D c)) (roundDisc o ρ)

/-- The crossing lies in the open disc. -/
def IsInner (D : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) (c : Fin D.numCrossings) : Prop :=
  ∀ z ∈ corners D c, discFun o ρ z < 0

/-- The points of a segment on the circle are few. -/
theorem finite_rimParams (D : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) (e : Fin D.numEdges) :
    {s ∈ Icc (0 : ℝ) 1 | discFun o ρ (point D e s) = 0}.Finite := by
  set v := D.head e - D.tail e with hv
  set a := v.1 ^ 2 + v.2 ^ 2 with ha
  set b := 2 * ((D.tail e).1 - o.1) * v.1 + 2 * ((D.tail e).2 - o.2) * v.2
  set γ := discFun o ρ (D.tail e) with hγ
  have ha0 : a ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg v.1) (sq_nonneg v.2)).1 h
    refine D.tail_ne_head e (sub_eq_zero.1 (?_ : D.head e - D.tail e = 0)).symm
    rw [← hv]
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h₁) (pow_eq_zero_iff two_ne_zero |>.1 h₂)
  refine ((Set.toFinite {(-b + Real.sqrt (discrim a b γ)) / (2 * a),
    (-b - Real.sqrt (discrim a b γ)) / (2 * a)}).subset ?_)
  rintro s ⟨-, hs⟩
  have hq : a * (s * s) + b * s + γ = 0 := by
    rw [← hs, point_eq]
    simp only [ha, hγ, discFun, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hv, b]
    ring
  have hd : 0 ≤ discrim a b γ := by
    rw [discrim_eq_sq_of_quadratic_eq_zero hq]
    positivity
  rcases (quadratic_eq_zero_iff ha0 (Real.mul_self_sqrt hd).symm s).1 hq with h | h <;> simp [h]

/-- The ends and the parameters of the points on the rim. -/
def rimCuts (D : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) (e : Fin D.numEdges) : Finset ℝ :=
  {0, 1} ∪ (finite_rimParams D o ρ e).toFinset

/-- The cuts. -/
theorem mem_rimCuts {e : Fin D.numEdges} {s : ℝ} :
    s ∈ rimCuts D o ρ e ↔
      s = 0 ∨ s = 1 ∨ s ∈ Icc (0 : ℝ) 1 ∧ discFun o ρ (point D e s) = 0 := by
  simp [rimCuts]

/-- The ends of a crossing segment are corners. -/
theorem segment_subset_hull {c : Fin D.numCrossings} {e : Fin D.numEdges}
    (he : e = D.overEdge c ∨ e = D.underEdge c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    point D e s ∈ convexHull ℝ (corners D c) := by
  refine (convex_convexHull ℝ (corners D c)).segment_subset ?_ ?_ (mem_segment_iff.2 ⟨s, hs, rfl⟩)
  · refine subset_convexHull ℝ _ ?_
    rcases he with rfl | rfl <;> simp [corners]
  · refine subset_convexHull ℝ _ ?_
    rcases he with rfl | rfl <;> simp [corners]

/-- The open disc is convex. -/
theorem discFun_neg_of_mem_hull {S : Set (ℝ × ℝ)} (hρ : 0 < ρ)
    (hS : ∀ z ∈ S, discFun o ρ z < 0) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    discFun o ρ x < 0 :=
  (mem_interior_iff_discFun hρ.ne').1 (convexHull_min
    (fun z hz => (mem_interior_iff_discFun hρ.ne').2 (hS z hz))
    (strictConvex_roundDisc o ρ).convex.interior hx)

namespace IsRimClear

variable (h : IsRimClear D o ρ)
include h

/-- No segment ends on the rim. -/
theorem head (e : Fin D.numEdges) : discFun o ρ (D.head e) ≠ 0 := by
  obtain ⟨e', he⟩ := (D.existsUnique_next e).exists
  exact he ▸ h.tail e'

/-- No point of a crossing is on the rim. -/
theorem crossing_ne {c : Fin D.numCrossings} {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (corners D c)) : discFun o ρ x ≠ 0 := by
  rcases h.crossing c with hc | hc
  · exact (discFun_neg_of_mem_hull h.radius_pos hc hx).ne
  · exact fun h0 => disjoint_left.1 hc hx (mem_roundDisc_iff_discFun.2 h0.le)

/-- The points on the rim can be cut. -/
theorem isCuts : IsCuts D (rimCuts D o ρ) where
  zero_mem e := mem_rimCuts.2 (.inl rfl)
  one_mem e := mem_rimCuts.2 (.inr (.inl rfl))
  subset e x hx := by
    rcases mem_rimCuts.1 hx with rfl | rfl | hx
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, hx.1]
  over_notMem c hc := by
    obtain ⟨h0, h1⟩ := overParam_mem c
    rcases mem_rimCuts.1 hc with e | e | ⟨hI, e⟩
    exacts [h0.ne' e, h1.ne e, h.crossing_ne (segment_subset_hull (.inl rfl) hI) e]
  under_notMem c hc := by
    obtain ⟨h0, h1⟩ := underParam_mem c
    rcases mem_rimCuts.1 hc with e | e | ⟨hI, e⟩
    exacts [h0.ne' e, h1.ne e, h.crossing_ne (segment_subset_hull (.inr rfl) hI) e]

/-- The diagram cut at the rim. -/
abbrev cut : DrawnDiagram := cutDiagram D (rimCuts D o ρ) h.isCuts

/-- A piece is in the disc or stays out of its interior. -/
theorem piece_cases (q : Fin h.cut.numEdges) :
    InDisc h.cut (roundDisc o ρ) q ∨
      ∀ s ∈ Icc (start q) (stop q), 0 ≤ discFun o ρ (point D (parent q) s) := by
  obtain ⟨-, h0, -, -, hl, h1, hb⟩ := h.isCuts.piece_spec q
  by_cases hneg : ∀ s ∈ Icc (start q) (stop q), 0 ≤ discFun o ρ (point D (parent q) s)
  · exact .inr hneg
  push Not at hneg
  obtain ⟨s, hs, hsn⟩ := hneg
  have hcont : Continuous fun t => discFun o ρ (point D (parent q) t) := by
    simp only [discFun, point_eq]
    fun_prop
  refine .inl ⟨mem_roundDisc_iff_discFun.2 ?_, mem_roundDisc_iff_discFun.2 ?_⟩
  · show discFun o ρ (point D (parent q) (start q)) ≤ 0
    by_contra hpos
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo' hs.1 hcont.continuousOn
      (⟨hsn, not_le.1 hpos⟩ : (0 : ℝ) ∈ Ioo _ _)
    rcases hb t (mem_rimCuts.2 (.inr (.inr
      ⟨⟨h0.trans ht.1.le, (ht.2.le.trans hs.2).trans h1⟩, ht0⟩))) with e | e
    · exact absurd e (not_le.2 ht.1)
    · exact absurd e (not_le.2 (ht.2.trans_le hs.2))
  · show discFun o ρ (point D (parent q) (stop q)) ≤ 0
    by_contra hpos
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hs.2 hcont.continuousOn
      (⟨hsn, not_le.1 hpos⟩ : (0 : ℝ) ∈ Ioo _ _)
    rcases hb t (mem_rimCuts.2 (.inr (.inr
      ⟨⟨h0.trans (hs.1.trans ht.1.le), ht.2.le.trans h1⟩, ht0⟩))) with e | e
    · exact absurd e (not_le.2 (hs.1.trans_lt ht.1))
    · exact absurd e (not_le.2 ht.2)

/-- A segment of the cut diagram lies in the disc or misses its interior. -/
theorem inDisc_or (q : Fin h.cut.numEdges) :
    InDisc h.cut (roundDisc o ρ) q ∨
      segment ℝ (h.cut.tail q) (h.cut.head q) ∩ interior (roundDisc o ρ) = ∅ := by
  refine (h.piece_cases q).imp_right fun hq => eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨hx, hx'⟩
  have hx₀ : x ∈ segment ℝ (point D (parent q) (start q)) (point D (parent q) (stop q)) := hx
  rw [segment_point (h.isCuts.piece_spec q).2.2.2.2.1.le] at hx₀
  obtain ⟨s, hs, rfl⟩ := hx₀
  exact (hq s hs).not_gt ((mem_interior_iff_discFun h.radius_pos.ne').1 hx')

/-- The segments of an inner crossing are in the disc. -/
theorem inDisc_of_isInner {c : Fin D.numCrossings} (hc : IsInner D o ρ c)
    {q : Fin h.cut.numEdges} (hq : parent q = D.overEdge c ∨ parent q = D.underEdge c) :
    InDisc h.cut (roundDisc o ρ) q := by
  obtain ⟨-, h0, h1, -, hl, h1', -⟩ := h.isCuts.piece_spec q
  exact ⟨mem_roundDisc_iff_discFun.2 (discFun_neg_of_mem_hull h.radius_pos hc
      (segment_subset_hull hq ⟨h0, h1.le⟩)).le,
    mem_roundDisc_iff_discFun.2 (discFun_neg_of_mem_hull h.radius_pos hc
      (segment_subset_hull hq ⟨h0.trans hl.le, h1'⟩)).le⟩

/-- A crossing that is not inner misses the disc. -/
theorem disjoint_of_not_isInner {c : Fin D.numCrossings} (hc : ¬IsInner D o ρ c) :
    Disjoint (convexHull ℝ (corners h.cut c)) (roundDisc o ρ) := by
  refine ((h.crossing c).resolve_left hc).mono_left ?_
  have hc' : corners h.cut c = pieceCorners h.isCuts c := by
    show ({point D (parent (h.isCuts.overPiece c)) (start (h.isCuts.overPiece c)),
      point D (parent (h.isCuts.overPiece c)) (stop (h.isCuts.overPiece c)),
      point D (parent (h.isCuts.underPiece c)) (start (h.isCuts.underPiece c)),
      point D (parent (h.isCuts.underPiece c)) (stop (h.isCuts.underPiece c))} : Set (ℝ × ℝ)) = _
    rw [IsCuts.parent_overPiece, IsCuts.parent_underPiece]
    rfl
  exact hc' ▸ h.isCuts.hull_subset c

/-- Two consecutive pieces in the disc do not meet on the rim. -/
theorem discFun_ne_of_inDisc {p q : Fin h.cut.numEdges} (hp : InDisc h.cut (roundDisc o ρ) p)
    (hq : InDisc h.cut (roundDisc o ρ) q) (hpq : h.cut.tail q = h.cut.head p) :
    discFun o ρ (h.cut.head p) ≠ 0 := by
  obtain rfl := h.isCuts.start_injective
    ((hpq : point D (parent q) (start q) = point D (parent p) (stop p)).trans
      (h.isCuts.point_start_nextPiece p).symm)
  obtain ⟨-, -, -, hm, hl, -, -⟩ := h.isCuts.piece_spec p
  by_cases h1 : stop p = 1
  · show discFun o ρ (point D (parent p) (stop p)) ≠ 0
    rw [h1, point_one]
    exact h.head _
  · have hl' := (h.isCuts.piece_spec (h.isCuts.nextPiece p)).2.2.2.2.1
    have hq' := hq.2
    change point D (parent (h.isCuts.nextPiece p)) (stop (h.isCuts.nextPiece p)) ∈ _ at hq'
    have hpar : parent (h.isCuts.nextPiece p) = parent p := by
      unfold IsCuts.nextPiece; rw [dif_neg h1, parent_pieceFrom]
    have hst : start (h.isCuts.nextPiece p) = stop p := by
      unfold IsCuts.nextPiece; rw [dif_neg h1, start_pieceFrom]
    rw [hpar] at hq'
    rw [hst] at hl'
    refine ((mem_interior_iff_discFun h.radius_pos.ne').1
      ((strictConvex_roundDisc o ρ).openSegment_subset hp.1 hq' ?_ ?_)).ne
    · exact fun e => (hl.trans hl').ne (point_injective _ e)
    · show point D (parent p) (stop p) ∈ openSegment ℝ (point D (parent p) (start p)) _
      rw [point, point, point, ← image_openSegment, openSegment_eq_Ioo (hl.trans hl')]
      exact mem_image_of_mem _ ⟨hl, hl'⟩

/-- **The cut diagram reaches the rim only at ends of pieces outside.** -/
theorem touchesRimAtEnds : TouchesRimAtEnds h.cut (roundDisc o ρ) := by
  intro q hq
  constructor
  · by_cases hz : discFun o ρ (h.cut.tail q) = 0
    · obtain ⟨p, hp⟩ := (h.cut.existsUnique_prev q).exists
      exact .inr ⟨p, fun hp' => h.discFun_ne_of_inDisc hp' hq hp.symm (hp ▸ hz), hp⟩
    · exact .inl ((mem_interior_iff_discFun h.radius_pos.ne').2
        (lt_of_le_of_ne (mem_roundDisc_iff_discFun.1 hq.1) hz))
  · by_cases hz : discFun o ρ (h.cut.head q) = 0
    · obtain ⟨p, hp⟩ := (h.cut.existsUnique_next q).exists
      exact .inr ⟨p, fun hp' => h.discFun_ne_of_inDisc hq hp' hp hz, hp⟩
    · exact .inl ((mem_interior_iff_discFun h.radius_pos.ne').2
        (lt_of_le_of_ne (mem_roundDisc_iff_discFun.1 hq.2) hz))

end IsRimClear

/-- Two crossings have the same four ends, over on over. -/
def SameEnds (D D' : DrawnDiagram) (c : Fin D.numCrossings) (c' : Fin D'.numCrossings) : Prop :=
  D.tail (D.overEdge c) = D'.tail (D'.overEdge c') ∧
    D.head (D.overEdge c) = D'.head (D'.overEdge c') ∧
    D.tail (D.underEdge c) = D'.tail (D'.underEdge c') ∧
    D.head (D.underEdge c) = D'.head (D'.underEdge c')

/-- Two diagrams differ only in the open disc: the rim is clear of both, and they have the same
segments with an end outside and the same crossings outside. -/
structure IsWindowPair (D D' : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) : Prop where
  /-- The rim is clear of the first. -/
  left : IsRimClear D o ρ
  /-- The rim is clear of the second. -/
  right : IsRimClear D' o ρ
  /-- All colours of the first are one. -/
  uncoloured : D.IsUncoloured
  /-- All colours of the second are one. -/
  uncoloured' : D'.IsUncoloured
  /-- An outer segment of the first is one of the second. -/
  segment : ∀ e, ¬(discFun o ρ (D.tail e) < 0 ∧ discFun o ρ (D.head e) < 0) →
    ∃ e', D'.tail e' = D.tail e ∧ D'.head e' = D.head e
  /-- An outer segment of the second is one of the first. -/
  segment' : ∀ e', ¬(discFun o ρ (D'.tail e') < 0 ∧ discFun o ρ (D'.head e') < 0) →
    ∃ e, D.tail e = D'.tail e' ∧ D.head e = D'.head e'
  /-- An outer crossing of the first is one of the second. -/
  outer : ∀ c, ¬IsInner D o ρ c → ∃ c', SameEnds D D' c c'
  /-- An outer crossing of the second is one of the first. -/
  outer' : ∀ c', ¬IsInner D' o ρ c' → ∃ c, SameEnds D D' c c'

/-- Crossings with the same ends are inner together. -/
theorem SameEnds.isInner_iff {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : SameEnds D D' c c') : IsInner D o ρ c ↔ IsInner D' o ρ c' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [IsInner, corners, h₁, h₂, h₃, h₄]

/-- A crossing is known by its four ends. -/
theorem SameEnds.unique {c : Fin D.numCrossings} {c' c'' : Fin D'.numCrossings}
    (h : SameEnds D D' c c') (h' : SameEnds D D' c c'') : c' = c'' := by
  have he : D'.overEdge c' = D'.overEdge c'' := by
    obtain ⟨z, hz, -⟩ := D'.existsUnique_prev (D'.overEdge c')
    exact (D'.existsUnique_next z).unique hz.symm ((h.1.symm.trans h'.1 ▸ hz).symm)
  exact Sum.inl_injective (D'.crossing_injective (a₁ := .inl c') (a₂ := .inl c'') he)

/-- A crossing is known by its four ends. -/
theorem SameEnds.unique_left {c c₀ : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : SameEnds D D' c c') (h' : SameEnds D D' c₀ c') : c = c₀ := by
  have he : D.overEdge c = D.overEdge c₀ := by
    obtain ⟨z, hz, -⟩ := D.existsUnique_prev (D.overEdge c)
    exact (D.existsUnique_next z).unique hz.symm ((h.1.trans h'.1.symm ▸ hz).symm)
  exact Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c₀) he)

/-- The crossing is inner exactly if the over piece of the cut diagram is in the disc. -/
theorem IsRimClear.isInner_iff (h : IsRimClear D o ρ) (c : Fin D.numCrossings) :
    IsInner D o ρ c ↔ InDisc h.cut (roundDisc o ρ) (h.cut.overEdge c) := by
  refine ⟨fun hc => h.inDisc_of_isInner hc (.inl (h.isCuts.parent_overPiece c)), fun hd => ?_⟩
  by_contra hc
  exact disjoint_left.1 (h.disjoint_of_not_isInner hc)
    (subset_convexHull ℝ _ (by simp [corners])) hd.1

/-- Crossings with the same ends stay such when both are cut at the rim. -/
theorem sameEnds_cut (hD : IsRimClear D o ρ) (hD' : IsRimClear D' o ρ) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (h : SameEnds D D' c c') : SameEnds hD.cut hD'.cut c c' := by
  have ho : point D' (D'.overEdge c') = point D (D.overEdge c) := by
    funext s
    simp only [point, h.1, h.2.1]
  have hu : point D' (D'.underEdge c') = point D (D.underEdge c) := by
    funext s
    simp only [point, h.2.2.1, h.2.2.2]
  obtain ⟨e₁, e₂⟩ := eq_params_of_crossesAt (c := c') (s := overParam D c) (s' := underParam D c)
    ((congrFun ho _).trans ((point_overParam c).trans (congrFun hu _).symm))
  have hS : rimCuts D' o ρ (D'.overEdge c') = rimCuts D o ρ (D.overEdge c) := by
    ext s; simp only [mem_rimCuts, ho]
  have hS' : rimCuts D' o ρ (D'.underEdge c') = rimCuts D o ρ (D.underEdge c) := by
    ext s; simp only [mem_rimCuts, hu]
  have k₁ : start (hD'.isCuts.overPiece c') = start (hD.isCuts.overPiece c) := by
    simp only [IsCuts.overPiece, start_pieceFrom, hS, e₁]
  have k₂ : start (hD'.isCuts.underPiece c') = start (hD.isCuts.underPiece c) := by
    simp only [IsCuts.underPiece, start_pieceFrom, hS', e₂]
  have k₃ : stop (hD'.isCuts.overPiece c') = stop (hD.isCuts.overPiece c) := by
    simp only [stop, k₁, IsCuts.parent_overPiece, hS]
  have k₄ : stop (hD'.isCuts.underPiece c') = stop (hD.isCuts.underPiece c) := by
    simp only [stop, k₂, IsCuts.parent_underPiece, hS']
  refine ⟨?_, ?_, ?_, ?_⟩
  · show point D (parent (hD.isCuts.overPiece c)) (start (hD.isCuts.overPiece c)) =
      point D' (parent (hD'.isCuts.overPiece c')) (start (hD'.isCuts.overPiece c'))
    rw [IsCuts.parent_overPiece, IsCuts.parent_overPiece, ho, k₁]
  · show point D (parent (hD.isCuts.overPiece c)) (stop (hD.isCuts.overPiece c)) =
      point D' (parent (hD'.isCuts.overPiece c')) (stop (hD'.isCuts.overPiece c'))
    rw [IsCuts.parent_overPiece, IsCuts.parent_overPiece, ho, k₃]
  · show point D (parent (hD.isCuts.underPiece c)) (start (hD.isCuts.underPiece c)) =
      point D' (parent (hD'.isCuts.underPiece c')) (start (hD'.isCuts.underPiece c'))
    rw [IsCuts.parent_underPiece, IsCuts.parent_underPiece, hu, k₂]
  · show point D (parent (hD.isCuts.underPiece c)) (stop (hD.isCuts.underPiece c)) =
      point D' (parent (hD'.isCuts.underPiece c')) (stop (hD'.isCuts.underPiece c'))
    rw [IsCuts.parent_underPiece, IsCuts.parent_underPiece, hu, k₄]

/-- Pieces with an end outside are pieces of both. -/
theorem exists_piece_eq (hD : IsRimClear D o ρ) (hD' : IsRimClear D' o ρ)
    (hseg : ∀ e, ¬(discFun o ρ (D.tail e) < 0 ∧ discFun o ρ (D.head e) < 0) →
      ∃ e', D'.tail e' = D.tail e ∧ D'.head e' = D.head e)
    {q : Fin hD.cut.numEdges} (hq : ¬InDisc hD.cut (roundDisc o ρ) q) :
    ∃ q', hD'.cut.tail q' = hD.cut.tail q ∧ hD'.cut.head q' = hD.cut.head q := by
  obtain ⟨hm, h0, h1, -, hl, h1', -⟩ := hD.isCuts.piece_spec q
  obtain ⟨e', ht, hh⟩ := hseg (parent q) fun ⟨ht, hh⟩ => hq (by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, point D (parent q) s ∈ roundDisc o ρ := fun s hs =>
      (strictConvex_roundDisc o ρ).convex.segment_subset (mem_roundDisc_iff_discFun.2 ht.le)
        (mem_roundDisc_iff_discFun.2 hh.le) (mem_segment_iff.2 ⟨s, hs, rfl⟩)
    exact ⟨key _ ⟨h0, h1.le⟩, key _ ⟨h0.trans hl.le, h1'⟩⟩)
  have hpt : point D' e' = point D (parent q) := by
    funext s
    simp only [point, ht, hh]
  have hS : rimCuts D' o ρ e' = rimCuts D o ρ (parent q) := by
    ext s
    simp only [mem_rimCuts, hpt]
  refine ⟨pieceFrom e' (start q) (hS ▸ hm) h1.ne, ?_, ?_⟩
  · show point D' (parent _) (start _) = point D (parent q) (start q)
    rw [parent_pieceFrom, start_pieceFrom, hpt]
  · show point D' (parent _) (stop _) = point D (parent q) (stop q)
    rw [stop, parent_pieceFrom, start_pieceFrom, hpt, hS]
    rfl

namespace IsWindowPair

variable (h : IsWindowPair D D' o ρ)
include h

/-- **Cut and renumbered, outer crossings first, the two diagrams agree outside.** -/
theorem exists_renumber :
    ∃ (m : ℕ) (σ : Equiv.Perm (Fin D.numCrossings)) (σ' : Equiv.Perm (Fin D'.numCrossings)),
      AgreeOutside (renumber h.left.cut σ) (renumber h.right.cut σ') (roundDisc o ρ) m ∧
      TouchesRimAtEnds (renumber h.left.cut σ) (roundDisc o ρ) ∧
      TouchesRimAtEnds (renumber h.right.cut σ') (roundDisc o ρ) ∧
      (∀ c, IsInner D o ρ c ↔ m ≤ (σ c : ℕ)) ∧ (∀ c, IsInner D' o ρ c ↔ m ≤ (σ' c : ℕ)) ∧
      ∀ c c', SameEnds D D' c c' → ¬IsInner D o ρ c → (σ c : ℕ) = σ' c' := by
  let X : Fin 2 → {E : DrawnDiagram // IsRimClear E o ρ} := ![⟨D, h.left⟩, ⟨D', h.right⟩]
  let C : Fin 2 → DrawnDiagram := fun e => (X e).2.cut
  have hout : ∀ e c, ¬InDisc (C e) (roundDisc o ρ) ((C e).overEdge c) ↔
      ¬IsInner (X e).1 o ρ c := fun e c => not_congr ((X e).2.isInner_iff c).symm
  have hsame : ∀ e e' c, ¬IsInner (X e).1 o ρ c → ∃ c', SameEnds (X e).1 (X e').1 c c' := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨fun c _ => ⟨c, rfl, rfl, rfl, rfl⟩, h.outer⟩, fun c hc => by
      obtain ⟨d, a₁, a₂, a₃, a₄⟩ := h.outer' c hc
      exact ⟨d, a₁.symm, a₂.symm, a₃.symm, a₄.symm⟩, fun c _ => ⟨c, rfl, rfl, rfl, rfl⟩⟩
  have hne : (interior (roundDisc o ρ)).Nonempty := by
    refine ⟨o, lt_mem_interior ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact sq_pos_of_pos h.left.radius_pos
  have hu : ∀ e, (C e).IsUncoloured := by
    simp only [Fin.forall_fin_two]
    exact ⟨fun q => h.uncoloured (parent q), fun q => h.uncoloured' (parent q)⟩
  have hcr : ∀ e c, InDisc (C e) (roundDisc o ρ) ((C e).overEdge c) ↔
      InDisc (C e) (roundDisc o ρ) ((C e).underEdge c) := by
    intro e c
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · exact (X e).2.inDisc_of_isInner (((X e).2.isInner_iff c).2 hd)
        (.inr ((X e).2.isCuts.parent_underPiece c))
    · refine ((X e).2.isInner_iff c).1 (by_contra fun hc => ?_)
      exact disjoint_left.1 ((X e).2.disjoint_of_not_isInner hc)
        (subset_convexHull ℝ _ (by simp [corners, C])) hd.1
  have hseg : {x | ∃ a, ¬InDisc (C 0) (roundDisc o ρ) a ∧ x = ((C 0).tail a, (C 0).head a)} =
      {x | ∃ a, ¬InDisc (C 1) (roundDisc o ρ) a ∧ x = ((C 1).tail a, (C 1).head a)} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q', ht, hh⟩ := exists_piece_eq h.left h.right h.segment hq
      exact ⟨q', fun hq' => hq ⟨ht ▸ hq'.1, hh ▸ hq'.2⟩, Prod.ext ht.symm hh.symm⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨q, ht, hh⟩ := exists_piece_eq h.right h.left h.segment' hq'
      exact ⟨q, fun hq => hq' ⟨ht ▸ hq.1, hh ▸ hq.2⟩, Prod.ext ht.symm hh.symm⟩
  have hends : ∀ e e' c, ¬InDisc (C e) (roundDisc o ρ) ((C e).overEdge c) →
      ∃ c', ¬InDisc (C e') (roundDisc o ρ) ((C e').overEdge c') ∧
        MoveStep.crossingEnds (C e') c' = MoveStep.crossingEnds (C e) c := by
    intro e e' c hd
    obtain ⟨c', hc'⟩ := hsame e e' c ((hout e c).1 hd)
    obtain ⟨a₁, a₂, a₃, a₄⟩ := sameEnds_cut (X e).2 (X e').2 hc'
    refine ⟨c', (hout e' c').2 fun hi => (hout e c).1 hd (hc'.isInner_iff.2 hi), ?_⟩
    exact (Prod.ext a₁ (Prod.ext a₂ (Prod.ext a₃ a₄))).symm
  obtain ⟨σ, m, hagree, hm⟩ := MoveStep.exists_agreeOutside_renumber (D := C)
    (strictConvex_roundDisc o ρ) (isCompact_roundDisc o ρ) hne hu (fun e => (X e).2.inDisc_or) hcr
    (fun e c hd => (((X e).2.disjoint_of_not_isInner ((hout e c).1 hd)).mono_right
      interior_subset).inter_eq) hseg hends
  have hσ : ∀ c, IsInner D o ρ c ↔ m ≤ (σ 0 c : ℕ) := fun c =>
    (h.left.isInner_iff c).trans (hm 0 c).symm
  have hσ' : ∀ c, IsInner D' o ρ c ↔ m ≤ (σ 1 c : ℕ) := fun c =>
    (h.right.isInner_iff c).trans (hm 1 c).symm
  refine ⟨m, σ 0, σ 1, hagree, h.left.touchesRimAtEnds, h.right.touchesRimAtEnds, hσ, hσ',
    fun c c' hcc hc => ?_⟩
  obtain ⟨-, -, -, -, -, -, hfit, -, hx⟩ := hagree
  have hlt : (σ 0 c : ℕ) < m := not_le.1 fun hle => hc ((hσ c).2 hle)
  let j : Fin D'.numCrossings := ⟨σ 0 c, hlt.trans_le hfit.1⟩
  have hj := hx (σ 0 c) j rfl hlt
  have hsym : (σ 0).symm (σ 0 c) = c := Equiv.symm_apply_apply _ _
  simp only [hsym] at hj
  obtain rfl : c' = (σ 1).symm j := SameEnds.unique (D := h.left.cut) (D' := h.right.cut)
    (sameEnds_cut h.left h.right hcc) hj
  exact (congrArg Fin.val ((σ 1).apply_symm_apply j)).symm

end IsWindowPair

end FloerLinks.Sweep

end
