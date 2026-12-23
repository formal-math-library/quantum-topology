/-
Every drawn diagram has an oriented code.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandColouring
import Canon.Lemmas.PlaneMap.GaussPlanar
import Mathlib.Analysis.Convex.Between

/-!
# The code of a drawn diagram

The segments of a drawn diagram, cut at the crossings, form a map drawn in the plane with straight
edges, so the signed Gauss code of the diagram is planar.  Its diagram code is read off the drawing.

## Main results

* `GlFoam.DrawnDiagram.isDrawing_marks`: the map of a drawn diagram.
* `GlFoam.DrawnDiagram.exists_isCodedBy`: every drawn diagram has an oriented code.
-/

namespace GlFoam.DrawnDiagram

open PlaneMap Reidemeister

variable (D : DrawnDiagram)

/-! ### Passages and marked points -/

/-- The segment of a passage: the over segment or the under segment of its crossing. -/
def passageEdge (p : Fin D.numCrossings × Bool) : Fin D.numEdges :=
  bif p.2 then D.overEdge p.1 else D.underEdge p.1

/-- Different passages lie on different segments. -/
theorem passageEdge_injective : Function.Injective D.passageEdge := by
  rintro ⟨c, o⟩ ⟨c', o'⟩ h
  have := @D.crossing_injective (bif o then .inl c else .inr c) (bif o' then .inl c' else .inr c')
  cases o <;> cases o' <;> simp_all [passageEdge]

/-- A segment with a passage is not plain. -/
theorem not_isPlain_passageEdge (p : Fin D.numCrossings × Bool) :
    ¬ D.IsPlain (D.passageEdge p) := by
  obtain ⟨c, o⟩ := p
  intro h
  cases o
  · exact (h c).2 rfl
  · exact (h c).1 rfl

/-- A segment that is not plain has a passage. -/
theorem exists_passageEdge_of_not_isPlain {e : Fin D.numEdges} (h : ¬ D.IsPlain e) :
    ∃ p, D.passageEdge p = e := by
  simp only [IsPlain, not_forall, not_and_or, not_not] at h
  obtain ⟨c, h | h⟩ := h
  · exact ⟨(c, true), h⟩
  · exact ⟨(c, false), h⟩

open Classical in
/-- The side from which a passage comes, or the passage that comes from a side: the strand from the
lower left passes over exactly at a positive crossing. -/
noncomputable def sidePerm : Equiv.Perm (Fin D.numCrossings × Bool) where
  toFun p := (p.1, p.2 == decide (D.IsPositive p.1))
  invFun p := (p.1, p.2 == decide (D.IsPositive p.1))
  left_inv := by
    rintro ⟨c, o⟩
    by_cases h : D.IsPositive c <;> cases o <;> simp [h]
  right_inv := by
    rintro ⟨c, o⟩
    by_cases h : D.IsPositive c <;> cases o <;> simp [h]

/-- The strand from the side of a passage is its segment. -/
theorem strand_sidePerm (p : Fin D.numCrossings × Bool) :
    D.strand (D.sidePerm p) = D.passageEdge p := by
  obtain ⟨c, o⟩ := p
  by_cases h : D.IsPositive c <;> cases o <;>
    simp [h, sidePerm, strand, passageEdge, leftStrand, rightStrand]

open Classical in
/-- The signed Gauss code of a drawn diagram. -/
noncomputable def gaussCode : GaussCode (Fin D.numCrossings) where
  nxt := (D.sidePerm.trans D.arcPerm).trans D.sidePerm.symm
  sgn c := decide (D.IsPositive c)
  loops := D.plainComponents.ncard

/-! ### The crossing points -/

/-- Two segments in different directions meet in one point at most. -/
theorem eq_of_cross_ne_zero {a b c d x y : ℝ × ℝ} (h : cross (b - a) (d - c) ≠ 0)
    (hx : x ∈ segment ℝ a b) (hx' : x ∈ segment ℝ c d) (hy : y ∈ segment ℝ a b)
    (hy' : y ∈ segment ℝ c d) : x = y := by
  rw [segment_eq_image'] at hx hx' hy hy'
  obtain ⟨r, -, rfl⟩ := hx
  obtain ⟨r', -, e⟩ := hx'
  obtain ⟨t, -, rfl⟩ := hy
  obtain ⟨t', -, e'⟩ := hy'
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  have e1' := congrArg Prod.fst e'
  have e2' := congrArg Prod.snd e'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at e1 e2 e1' e2'
  have key : (r - t) * cross (b - a) (d - c) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination (d.1 - c.1) * (e2 - e2') - (d.2 - c.2) * (e1 - e1')
  rw [sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right h)]

/-- The crossing point lies inside the segments of both passages. -/
theorem crossingPoint_mem_openSegment (c : Fin D.numCrossings) (o : Bool) :
    D.crossingPoint c ∈ openSegment ℝ (D.tail (D.passageEdge (c, o)))
      (D.head (D.passageEdge (c, o))) := by
  cases o
  · exact (D.crossingPoint_mem c).2
  · exact (D.crossingPoint_mem c).1

/-- The crossing point lies on the segments of both passages. -/
theorem crossingPoint_mem_segment (c : Fin D.numCrossings) (o : Bool) :
    D.crossingPoint c ∈ segment ℝ (D.tail (D.passageEdge (c, o))) (D.head (D.passageEdge (c, o))) :=
  openSegment_subset_segment ℝ _ _ (D.crossingPoint_mem_openSegment c o)

/-- No segment starts at its crossing point. -/
theorem crossingPoint_ne_tail (c : Fin D.numCrossings) (o : Bool) :
    D.crossingPoint c ≠ D.tail (D.passageEdge (c, o)) := fun h =>
  D.tail_ne_head _ (left_mem_openSegment_iff.1 (h ▸ D.crossingPoint_mem_openSegment c o))

/-- No segment ends at its crossing point. -/
theorem crossingPoint_ne_head (c : Fin D.numCrossings) (o : Bool) :
    D.crossingPoint c ≠ D.head (D.passageEdge (c, o)) := fun h =>
  D.tail_ne_head _ (right_mem_openSegment_iff.1 (h ▸ D.crossingPoint_mem_openSegment c o))

/-- The directions of the two segments of a crossing are different. -/
theorem cross_passageEdge_ne_zero (c : Fin D.numCrossings) :
    cross (D.head (D.passageEdge (c, true)) - D.tail (D.passageEdge (c, true)))
      (D.head (D.passageEdge (c, false)) - D.tail (D.passageEdge (c, false))) ≠ 0 :=
  (D.crosses c).1

/-- A common point of two segments is an end of the first or the point at which they cross. -/
theorem eq_or_crossingPoint {e e' : Fin D.numEdges} (hne : e ≠ e') {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hx' : x ∈ segment ℝ (D.tail e') (D.head e')) :
    x = D.tail e ∨ x = D.head e ∨
      ∃ c o, D.passageEdge (c, o) = e ∧ D.passageEdge (c, !o) = e' ∧ x = D.crossingPoint c := by
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e)
  · rcases (D.meet e e' hne hc ⟨hx, hx'⟩).1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hX := D.crossingPoint_mem_segment
    obtain ⟨c, hc⟩ := not_forall.1 hc
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (D.overEdge c = e ∧ D.underEdge c = e') ∨
      (D.overEdge c = e' ∧ D.underEdge c = e) := by tauto
    · exact Or.inr (Or.inr ⟨c, true, rfl, rfl,
        eq_of_cross_ne_zero (D.cross_passageEdge_ne_zero c) hx hx' (hX c true) (hX c false)⟩)
    · exact Or.inr (Or.inr ⟨c, false, rfl, rfl,
        eq_of_cross_ne_zero (D.cross_passageEdge_ne_zero c) hx' hx (hX c true) (hX c false)⟩)

/-- A crossing point on a segment is a crossing point of this segment. -/
theorem exists_passageEdge_of_crossingPoint_mem {c : Fin D.numCrossings} {e : Fin D.numEdges}
    (h : D.crossingPoint c ∈ segment ℝ (D.tail e) (D.head e)) : ∃ o, D.passageEdge (c, o) = e := by
  by_contra hcon
  rw [not_exists] at hcon
  rcases D.eq_or_crossingPoint (hcon true)
    (D.crossingPoint_mem_segment c true) h with h | h | ⟨c', o, h, h', -⟩
  · exact D.crossingPoint_ne_tail c true h
  · exact D.crossingPoint_ne_head c true h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (D.passageEdge_injective h)
    exact hcon false h'

/-- Different crossings have different points. -/
theorem crossingPoint_injective : Function.Injective D.crossingPoint := by
  intro c c' h
  obtain ⟨o, ho⟩ := D.exists_passageEdge_of_crossingPoint_mem (c := c)
    (h ▸ D.crossingPoint_mem_segment c' true)
  exact congrArg Prod.fst (D.passageEdge_injective ho)

/-! ### The map of a drawn diagram -/

open Classical in
/-- The next marked point: the marked points are the passages and the tails of the segments. -/
noncomputable def markNext : Equiv.Perm (Marked D.numCrossings (Fin D.numEdges)) :=
  Equiv.ofBijective
    (Sum.elim (fun p => Sum.inr (D.succEdge (D.passageEdge p))) fun e =>
      if h : ∃ p, D.passageEdge p = e then Sum.inl h.choose else Sum.inr (D.succEdge e)) <|
    Finite.injective_iff_bijective.1 <| by
      rintro (p | e) (p' | e') h
      · exact congrArg Sum.inl
          (D.passageEdge_injective (D.succEdge.injective (Sum.inr_injective h)))
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with h'
        exact absurd ⟨p, D.succEdge.injective (Sum.inr_injective h)⟩ h'
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with h'
        exact absurd ⟨p', (D.succEdge.injective (Sum.inr_injective h)).symm⟩ h'
      · simp only [Sum.elim_inr] at h
        split_ifs at h with h₁ h₂ h₂
        · rw [← h₁.choose_spec, ← h₂.choose_spec, Sum.inl_injective h]
        · rw [D.succEdge.injective (Sum.inr_injective h)]

/-- After a passage comes the end of its segment. -/
theorem markNext_inl (p : Fin D.numCrossings × Bool) :
    D.markNext (Sum.inl p) = Sum.inr (D.succEdge (D.passageEdge p)) := rfl

/-- After the tail of a segment comes its passage. -/
theorem markNext_passageEdge (p : Fin D.numCrossings × Bool) :
    D.markNext (Sum.inr (D.passageEdge p)) = Sum.inl p := by
  have h : ∃ p', D.passageEdge p' = D.passageEdge p := ⟨p, rfl⟩
  exact (dif_pos h).trans (congrArg Sum.inl (D.passageEdge_injective h.choose_spec))

/-- After the tail of a plain segment comes its end. -/
theorem markNext_of_isPlain {e : Fin D.numEdges} (h : D.IsPlain e) :
    D.markNext (Sum.inr e) = Sum.inr (D.succEdge e) :=
  dif_neg fun ⟨p, hp⟩ => D.not_isPlain_passageEdge p (hp ▸ h)

/-- The place of a marked point. -/
noncomputable def markPlace : Marked D.numCrossings (Fin D.numEdges) → ℝ × ℝ :=
  Sum.elim (fun p => D.crossingPoint p.1) D.tail

/-- The segment after a marked point is a part of a segment of the diagram. -/
theorem markPlace_next_cases (q : Marked D.numCrossings (Fin D.numEdges)) :
    (∃ c o, q = Sum.inl (c, o) ∧ D.markPlace q = D.crossingPoint c ∧
      D.markPlace (D.markNext q) = D.head (D.passageEdge (c, o))) ∨
    (∃ c o, q = Sum.inr (D.passageEdge (c, o)) ∧
      D.markPlace q = D.tail (D.passageEdge (c, o)) ∧
      D.markPlace (D.markNext q) = D.crossingPoint c) ∨
    ∃ e, D.IsPlain e ∧ q = Sum.inr e ∧ D.markPlace q = D.tail e ∧
      D.markPlace (D.markNext q) = D.head e := by
  rcases q with ⟨c, o⟩ | e
  · exact Or.inl ⟨c, o, rfl, rfl, D.tail_succEdge _⟩
  · by_cases h : D.IsPlain e
    · refine Or.inr (Or.inr ⟨e, h, rfl, rfl, ?_⟩)
      rw [D.markNext_of_isPlain h]
      exact D.tail_succEdge e
    · obtain ⟨⟨c, o⟩, rfl⟩ := D.exists_passageEdge_of_not_isPlain h
      refine Or.inr (Or.inl ⟨c, o, rfl, rfl, ?_⟩)
      rw [D.markNext_passageEdge]
      rfl

/-- The segment of the diagram on which the edge after a marked point lies. -/
def markEdge : Marked D.numCrossings (Fin D.numEdges) → Fin D.numEdges :=
  Sum.elim D.passageEdge id

/-- The edge after a marked point lies on its segment. -/
theorem mem_segment_markEdge {q : Marked D.numCrossings (Fin D.numEdges)} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.markPlace q) (D.markPlace (D.markNext q))) :
    x ∈ segment ℝ (D.tail (D.markEdge q)) (D.head (D.markEdge q)) := by
  have hX := D.crossingPoint_mem_segment
  rcases D.markPlace_next_cases q with ⟨c, o, rfl, h₁, h₂⟩ | ⟨c, o, rfl, h₁, h₂⟩ |
    ⟨e, -, rfl, h₁, h₂⟩ <;> rw [h₁, h₂] at hx
  · exact (convex_segment _ _).segment_subset (hX c o) (right_mem_segment ℝ _ _) hx
  · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hX c o) hx
  · exact hx

/-- The ends and the crossing point of a segment are ends of the edges on it. -/
theorem eq_markPlace_of_mem {q : Marked D.numCrossings (Fin D.numEdges)} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.markPlace q) (D.markPlace (D.markNext q)))
    (h : x = D.tail (D.markEdge q) ∨ x = D.head (D.markEdge q) ∨
      ∃ c o, D.passageEdge (c, o) = D.markEdge q ∧ x = D.crossingPoint c) :
    x = D.markPlace q ∨ x = D.markPlace (D.markNext q) := by
  have hX := fun c o => mem_segment_iff_wbtw.1 (D.crossingPoint_mem_segment c o)
  rcases D.markPlace_next_cases q with ⟨c, o, rfl, h₁, h₂⟩ | ⟨c, o, rfl, h₁, h₂⟩ |
    ⟨e, he, rfl, h₁, h₂⟩ <;> rw [h₁, h₂] at hx ⊢ <;> rw [mem_segment_iff_wbtw] at hx
  · rcases h with rfl | rfl | ⟨c', o', h, rfl⟩
    · exact absurd ((wbtw_swap_left_iff ℝ _).1 ⟨hx, hX c o⟩) (D.crossingPoint_ne_tail c o)
    · exact Or.inr rfl
    · exact Or.inl (congrArg D.crossingPoint (Prod.mk.inj (D.passageEdge_injective h)).1)
  · rcases h with rfl | rfl | ⟨c', o', h, rfl⟩
    · exact Or.inl rfl
    · exact absurd ((wbtw_swap_right_iff ℝ _).1 ⟨hX c o, hx⟩) (D.crossingPoint_ne_head c o)
    · exact Or.inr (congrArg D.crossingPoint (Prod.mk.inj (D.passageEdge_injective h)).1)
  · rcases h with rfl | rfl | ⟨c', o', h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h' : D.passageEdge (c', o') = e := h
      exact absurd he (h' ▸ D.not_isPlain_passageEdge _)

/-- A common point of the two halves of a segment is its crossing point. -/
theorem eq_crossingPoint_of_mem {c : Fin D.numCrossings} {o : Bool} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail (D.passageEdge (c, o))) (D.crossingPoint c))
    (hx' : x ∈ segment ℝ (D.crossingPoint c) (D.head (D.passageEdge (c, o)))) :
    x = D.crossingPoint c := by
  have hX := mem_segment_iff_wbtw.1 (D.crossingPoint_mem_segment c o)
  rw [mem_segment_iff_wbtw] at hx hx'
  exact (wbtw_swap_left_iff ℝ _).1 ⟨hX.trans_left_right hx, hx'⟩

/-- The edges after two marked points meet at most in end points. -/
theorem eq_markPlace_of_mem_of_mem {q q' : Marked D.numCrossings (Fin D.numEdges)} (hne : q ≠ q')
    {x : ℝ × ℝ} (hx : x ∈ segment ℝ (D.markPlace q) (D.markPlace (D.markNext q)))
    (hx' : x ∈ segment ℝ (D.markPlace q') (D.markPlace (D.markNext q'))) :
    x = D.markPlace q ∨ x = D.markPlace (D.markNext q) := by
  refine D.eq_markPlace_of_mem hx ?_
  by_cases he : D.markEdge q = D.markEdge q'
  · refine Or.inr (Or.inr ?_)
    rcases q with ⟨c, o⟩ | e <;> rcases q' with ⟨c', o'⟩ | e'
    · exact absurd (congrArg Sum.inl (D.passageEdge_injective he)) hne
    · obtain rfl : D.passageEdge (c, o) = e' := he
      rw [D.markNext_passageEdge] at hx'
      rw [D.markNext_inl] at hx
      exact ⟨c, o, rfl, D.eq_crossingPoint_of_mem hx' (D.tail_succEdge _ ▸ hx)⟩
    · obtain rfl : e = D.passageEdge (c', o') := he
      rw [D.markNext_passageEdge] at hx
      rw [D.markNext_inl] at hx'
      exact ⟨c', o', rfl, D.eq_crossingPoint_of_mem hx (D.tail_succEdge _ ▸ hx')⟩
    · exact absurd (congrArg Sum.inr he) hne
  · rcases D.eq_or_crossingPoint he (D.mem_segment_markEdge hx) (D.mem_segment_markEdge hx') with
      h | h | ⟨c, o, h, -, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, o, h, h'⟩)

/-- **The map of a drawn diagram.**  The segments of a drawn diagram, cut at the crossings, form a
map drawn in the plane with straight edges. -/
theorem isDrawing_marks :
    IsDrawing (markSigma D.gaussCode.sgn) (markAlpha D.markNext) fun x => D.markPlace x.1 := by
  refine isDrawing_of_marks
    (v := fun c o => D.head (D.passageEdge (c, o)) - D.tail (D.passageEdge (c, o)))
    (fun c => rfl) ?_ (fun q => ?_)
    (fun q q' hne x hx hx' => D.eq_markPlace_of_mem_of_mem hne hx hx') (fun c o => ?_)
    D.cross_passageEdge_ne_zero (fun c => by classical exact decide_eq_true_iff)
  · rintro (⟨c, o⟩ | e) (⟨c', o'⟩ | e') h
    · obtain rfl := D.crossingPoint_injective h
      by_cases ho : o' = o
      · exact Or.inl (by rw [ho])
      · exact Or.inr ⟨c, o, rfl, by rw [Bool.eq_not_iff.2 ho]⟩
    · have h' : D.crossingPoint c = D.tail e' := h
      obtain ⟨o', rfl⟩ := D.exists_passageEdge_of_crossingPoint_mem (c := c) (e := e')
        (h'.symm ▸ left_mem_segment ℝ _ _)
      exact absurd h' (D.crossingPoint_ne_tail c o')
    · have h' : D.crossingPoint c' = D.tail e := h.symm
      obtain ⟨o', rfl⟩ := D.exists_passageEdge_of_crossingPoint_mem (c := c') (e := e)
        (h'.symm ▸ left_mem_segment ℝ _ _)
      exact absurd h' (D.crossingPoint_ne_tail c' o')
    · obtain ⟨e₀, h₀, -⟩ := D.existsUnique_prev e
      exact Or.inl (congrArg Sum.inr
        ((D.existsUnique_next e₀).unique h₀.symm (Eq.trans (Eq.symm h) h₀.symm)))
  · rcases D.markPlace_next_cases q with ⟨c, o, -, h₁, h₂⟩ | ⟨c, o, -, h₁, h₂⟩ |
      ⟨e, -, -, h₁, h₂⟩ <;> rw [h₁, h₂]
    · exact (D.crossingPoint_ne_head c o).symm
    · exact D.crossingPoint_ne_tail c o
    · exact (D.tail_ne_head e).symm
  · have hX := D.crossingPoint_mem_openSegment c o
    rw [openSegment_eq_image'] at hX
    obtain ⟨t, ⟨h0, h1⟩, ht⟩ := hX
    have ht' : D.markPlace (Sum.inl (c, o)) = D.tail (D.passageEdge (c, o)) +
        t • (D.head (D.passageEdge (c, o)) - D.tail (D.passageEdge (c, o))) := ht.symm
    have hs : D.markNext.symm (Sum.inl (c, o)) = Sum.inr (D.passageEdge (c, o)) :=
      (Equiv.symm_apply_eq _).2 (D.markNext_passageEdge _).symm
    refine ⟨⟨1 - t, sub_pos.2 h1, ?_⟩, ⟨t, h0, ?_⟩⟩
    · rw [ht', D.markNext_inl]
      change D.tail (D.succEdge _) - _ = _
      rw [D.tail_succEdge]
      module
    · rw [ht', hs]
      change D.tail _ - _ = _
      module

/-! ### The code -/

/-- Between a passage and the next one there are only tails of segments. -/
theorem exists_markNext_pow (p : Fin D.numCrossings × Bool) :
    ∃ m : ℕ, (D.markNext ^ (m + 1)) (Sum.inl p) = Sum.inl (D.gaussCode.nxt p) ∧
      ∀ j, 1 ≤ j → j ≤ m → ∃ e, (D.markNext ^ j) (Sum.inl p) = Sum.inr e := by
  have key : ∀ k ≤ D.arcLength (D.sidePerm p), (D.markNext ^ (k + 1)) (Sum.inl p) =
      Sum.inr (D.succEdge^[k + 1] (D.strand (D.sidePerm p))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, D.markNext_inl, D.strand_sidePerm, Function.iterate_one]
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hk),
        D.markNext_of_isPlain (D.isPlain_iterate hk), Function.iterate_succ_apply' _ (k + 1)]
  refine ⟨D.arcLength (D.sidePerm p) + 1, ?_, fun j h₁ h₂ => ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, key _ le_rfl, ← D.strand_arcEnd]
    have h := D.strand_sidePerm (D.sidePerm.symm (D.arcEnd (D.sidePerm p)))
    rw [Equiv.apply_symm_apply] at h
    rw [h, D.markNext_passageEdge]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact ⟨_, key k (Nat.le_of_succ_le_succ h₂)⟩

/-- The signed Gauss code of a drawn diagram is planar. -/
theorem planar_gaussCode : D.gaussCode.Planar :=
  GaussCode.planar_of_isDrawing D.isDrawing_marks D.exists_markNext_pow

/-- **Every drawn diagram has an oriented code.** -/
theorem exists_isCodedBy : ∃ (P : Diagram.PD) (o : P.Orientation), D.IsCodedBy P o := by
  have := D.planar_gaussCode
  have hin : ∀ s l : Bool, GaussCode.inSlot s (l == s) =
      (bif s then 3 else 0) + bif l then 0 else 1 := by decide
  have hout : ∀ s l : Bool, GaussCode.outSlot s (l == s) =
      (bif s then 3 else 0) + bif l then 2 else 3 := by decide
  have hlow : ∀ s : Bool, GaussCode.slotOut s (bif s then 3 else 0) = false ∧
      GaussCode.slotOut s ((bif s then 3 else 0) + 1) = false := by decide
  have hover : ∀ s : Bool, GaussCode.slotUpper (bif s then 3 else 0) = s := by decide
  refine ⟨D.gaussCode.toPD, D.gaussCode.orientation, Equiv.refl _,
    fun c => bif D.gaussCode.sgn c then 3 else 0, fun c => hlow _, fun c => ?_, ?_, rfl⟩
  · classical
    rw [GaussCode.toPD_isOver, hover]
    exact decide_eq_true_iff
  · intro c c' l l' h
    have h' : (c', l') = D.arcEnd (c, l) :=
      D.strand_injective ((D.arcTo_iff (c, l) (D.strand (c', l'))).1 h)
    have e := D.gaussCode.edge_outDart (D.sidePerm.symm (c, l))
    have hn : D.gaussCode.nxt (D.sidePerm.symm (c, l)) = D.sidePerm.symm (c', l') := by
      rw [h']
      exact congrArg (fun x => D.sidePerm.symm (D.arcPerm x)) (Equiv.apply_symm_apply _ _)
    rw [hn] at e
    rw [← hout, ← hin]
    exact e

end GlFoam.DrawnDiagram
