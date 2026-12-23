/-
The boundary of a rectangle with further corners on its sides.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Links2.PlanePolygon.Inscribed

/-!
# Rectangles with further corners on their sides

The boundary of a rectangle is a closed curve made of four line segments. Finitely many points on
it, among them the four corners of the rectangle, are the vertices of a simple polygon that bounds
the rectangle and has it on the left of its sides.

## Main results

* `Published2.Polygon.rectangleLoop`: the boundary of a rectangle.
* `Published2.Polygon.isSimple_rectangle`: the polygon is simple.
* `Published2.Polygon.inside_rectangle`: it bounds the rectangle.
* `Published2.Polygon.left_mem_inside_rectangle`: the rectangle is on the left of its sides.
-/

open Set Complex Filter
open scoped Topology

namespace Published2.Polygon

/-- The boundary of the rectangle with the corners `0`, `-w i`, `l - w i` and `l`, run through
counterclockwise at unit speed. -/
noncomputable def rectangleLoop (w l s : ℝ) : ℂ :=
  if s ≤ w then ⟨0, -s⟩ else if s ≤ w + l then ⟨s - w, -w⟩
    else if s ≤ w + l + w then ⟨l, s - (w + l + w)⟩ else ⟨w + l + (w + l) - s, 0⟩

variable {w l s : ℝ}

/-- The loop runs down the left side. -/
theorem rectangleLoop_left (h : s ≤ w) : rectangleLoop w l s = ⟨0, -s⟩ :=
  if_pos h

/-- The loop runs along the lower side. -/
theorem rectangleLoop_bottom (h : w ≤ s) (h' : s ≤ w + l) : rectangleLoop w l s = ⟨s - w, -w⟩ := by
  unfold rectangleLoop
  split_ifs with h1
  · rw [h1.antisymm h, sub_self]
  · rfl

/-- The loop runs up the right side. -/
theorem rectangleLoop_right (hl : 0 < l) (h : w + l ≤ s) (h' : s ≤ w + l + w) :
    rectangleLoop w l s = ⟨l, s - (w + l + w)⟩ := by
  unfold rectangleLoop
  split_ifs with h1 h2
  · linarith
  · rw [h2.antisymm h]
    exact Complex.ext (by simp) (by simp)
  · rfl

/-- The loop runs along the upper side. -/
theorem rectangleLoop_top (hw : 0 < w) (hl : 0 < l) (h : w + l + w ≤ s) :
    rectangleLoop w l s = ⟨w + l + (w + l) - s, 0⟩ := by
  unfold rectangleLoop
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · rw [h3.antisymm h]
    exact Complex.ext (by simp) (by simp)
  · rfl

/-- The half turn of the rectangle about its centre maps the loop to itself. -/
theorem rectangleLoop_add (hw : 0 < w) (hl : 0 < l) (hs : s ∈ Icc 0 (w + l)) :
    rectangleLoop w l (w + l + s) = ⟨l, -w⟩ - rectangleLoop w l s := by
  rcases le_total s w with h | h
  · rw [rectangleLoop_left h, rectangleLoop_right hl (by linarith [hs.1]) (by linarith)]
    exact Complex.ext (by simp) (by simp; ring)
  · rw [rectangleLoop_bottom h hs.2, rectangleLoop_top hw hl (by linarith)]
    exact Complex.ext (by simp; ring) (by simp)

/-- The loop is closed. -/
theorem rectangleLoop_end (hw : 0 < w) (hl : 0 < l) :
    rectangleLoop w l (w + l + (w + l)) = rectangleLoop w l 0 := by
  rw [rectangleLoop_left hw.le, rectangleLoop_top hw hl (by linarith)]
  exact Complex.ext (by simp) (by simp)

/-- The loop runs along every side at constant speed. -/
theorem lineMap_rectangleLoop (hw : 0 < w) (hl : 0 < l) {a b x : ℝ} (hab : a ≤ b)
    (hx : x ∈ Icc (0 : ℝ) 1) (h : b ≤ w ∨ (w ≤ a ∧ b ≤ w + l) ∨ (w + l ≤ a ∧ b ≤ w + l + w) ∨
      w + l + w ≤ a) :
    AffineMap.lineMap (rectangleLoop w l a) (rectangleLoop w l b) x =
      rectangleLoop w l (AffineMap.lineMap a b x) := by
  have hc : AffineMap.lineMap a b x = a + x * (b - a) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, add_comm]
  have h1 : a ≤ a + x * (b - a) := by nlinarith [hx.1]
  have h2 : a + x * (b - a) ≤ b := by nlinarith [hx.2]
  rw [hc]
  rcases h with h | h | h | h
  · rw [rectangleLoop_left (hab.trans h), rectangleLoop_left h, rectangleLoop_left (h2.trans h)]
    exact Complex.ext (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring)
  · rw [rectangleLoop_bottom h.1 (hab.trans h.2), rectangleLoop_bottom (h.1.trans hab) h.2,
      rectangleLoop_bottom (h.1.trans h1) (h2.trans h.2)]
    exact Complex.ext (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply])
  · rw [rectangleLoop_right hl h.1 (hab.trans h.2), rectangleLoop_right hl (h.1.trans hab) h.2,
      rectangleLoop_right hl (h.1.trans h1) (h2.trans h.2)]
    exact Complex.ext (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring)
  · rw [rectangleLoop_top hw hl h, rectangleLoop_top hw hl (h.trans hab),
      rectangleLoop_top hw hl (h.trans h1)]
    exact Complex.ext (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply])

/-- The loop does not cross itself. -/
theorem injOn_rectangleLoop (hw : 0 < w) (hl : 0 < l) :
    InjOn (rectangleLoop w l) (Ico 0 (w + l + (w + l))) := by
  intro s hs t ht h
  have h1 := congrArg re h
  have h2 := congrArg im h
  unfold rectangleLoop at h1 h2
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  split_ifs at h1 h2 <;> simp only at h1 h2 <;> linarith

/-- The loop runs once round the rectangle. -/
theorem image_rectangleLoop (hw : 0 < w) (hl : 0 < l) :
    rectangleLoop w l '' Icc 0 (w + l + (w + l)) = frontier (Icc 0 l ×ℂ Icc (-w) 0) := by
  rw [frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc hl.le, frontier_Icc (by linarith)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hs0, hs1⟩ := hs
    unfold rectangleLoop
    split_ifs
    · exact .inr ⟨.inl rfl, by simp; constructor <;> linarith⟩
    · exact .inl ⟨by simp; constructor <;> linarith, .inl rfl⟩
    · exact .inr ⟨.inr rfl, by simp; constructor <;> linarith⟩
    · exact .inl ⟨by simp; constructor <;> linarith, .inr rfl⟩
  · rintro ⟨x, y⟩ (⟨⟨h0, h1⟩, h⟩ | ⟨h, h0, h1⟩) <;> simp only at h0 h1
    · rcases h with h | h
      · obtain rfl : y = -w := h
        exact ⟨w + x, ⟨by linarith, by linarith⟩,
          (rectangleLoop_bottom (by linarith) (by linarith)).trans (Complex.ext (by simp) rfl)⟩
      · obtain rfl : y = 0 := h
        exact ⟨w + l + (w + l) - x, ⟨by linarith, by linarith⟩,
          (rectangleLoop_top hw hl (by linarith)).trans (Complex.ext (by simp) rfl)⟩
    · rcases h with h | h
      · obtain rfl : x = 0 := h
        exact ⟨-y, ⟨by linarith, by linarith⟩,
          (rectangleLoop_left (by linarith)).trans (Complex.ext rfl (by simp))⟩
      · obtain rfl : x = l := h
        exact ⟨w + x + w + y, ⟨by linarith, by linarith⟩,
          (rectangleLoop_right hl (by linarith) (by linarith)).trans (Complex.ext rfl (by simp))⟩

variable {T : Finset ℝ}

/-- Every arc lies on one side of the rectangle if the corners are among the times. -/
theorem side_cases (h1 : w ∈ T) (h2 : w + l ∈ T) (h3 : w + l + w ∈ T) (i : Fin T.card) {M : ℝ} :
    stopTime T M i ≤ w ∨ (w ≤ T.orderEmbOfFin rfl i ∧ stopTime T M i ≤ w + l) ∨
      (w + l ≤ T.orderEmbOfFin rfl i ∧ stopTime T M i ≤ w + l + w) ∨
        w + l + w ≤ T.orderEmbOfFin rfl i := by
  rcases le_or_stopTime_le h1 i with h | h
  · rcases le_or_stopTime_le h2 i with h' | h'
    · rcases le_or_stopTime_le h3 i with h'' | h''
      · exact .inr (.inr (.inr h''))
      · exact .inr (.inr (.inl ⟨h', h''⟩))
    · exact .inr (.inl ⟨h, h'⟩)
  · exact .inl h

section

variable (hw : 0 < w) (hl : 0 < l) (hT : ∀ t ∈ T, t ∈ Ico 0 (w + l + (w + l))) (h0 : 0 ∈ T)
  (h1 : w ∈ T) (h2 : w + l ∈ T) (h3 : w + l + w ∈ T)

include hw hl hT h0 h1 h2 h3

/-- **The sides** of the polygon run along the loop. -/
theorem edgePath_rectangle (i : Fin T.card) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (inscribed (rectangleLoop w l) T).edgePath ℝ i x = rectangleLoop w l
      (AffineMap.lineMap (T.orderEmbOfFin rfl i) (stopTime T (w + l + (w + l)) i) x) := by
  rw [edgePath_inscribed h0 (fun t ht => (hT t ht).1) (rectangleLoop_end hw hl)]
  exact lineMap_rectangleLoop hw hl (lt_stopTime (fun t ht => (hT t ht).2) i).le hx
    (side_cases h1 h2 h3 i)

/-- A side of the polygon is an arc of the loop. -/
theorem edgeSet_rectangle (i : Fin T.card) : (inscribed (rectangleLoop w l) T).edgeSet ℝ i =
    rectangleLoop w l '' Icc (T.orderEmbOfFin rfl i) (stopTime T (w + l + (w + l)) i) := by
  rw [Polygon.edgeSet_eq_image_edgePath, ← segment_eq_Icc
    (lt_stopTime (fun t ht => (hT t ht).2) i).le, segment_eq_image_lineMap, image_image]
  exact image_congr fun x hx => edgePath_rectangle hw hl hT h0 h1 h2 h3 i hx

/-- **The polygon is simple.** -/
theorem isSimple_rectangle : IsSimple (inscribed (rectangleLoop w l) T) :=
  isSimple_inscribed h0 hT (rectangleLoop_end hw hl)
    (Finset.two_lt_card.2 ⟨0, h0, w, h1, w + l, h2, hw.ne, by linarith, by linarith⟩)
    (injOn_rectangleLoop hw hl) (edgeSet_rectangle hw hl hT h0 h1 h2 h3)

/-- The boundary of the polygon is that of the rectangle. -/
theorem boundary_rectangle : (inscribed (rectangleLoop w l) T).boundary ℝ =
    frontier (Icc 0 l ×ℂ Icc (-w) 0) :=
  (boundary_inscribed h0 hT (rectangleLoop_end hw hl)
    (edgeSet_rectangle hw hl hT h0 h1 h2 h3)).trans (image_rectangleLoop hw hl)

/-- **The polygon bounds the rectangle.** -/
theorem inside_rectangle : Jordan.inside ((inscribed (rectangleLoop w l) T).boundary ℝ) =
    Ioo 0 l ×ℂ Ioo (-w) 0 := by
  have hi : interior (Icc 0 l ×ℂ Icc (-w) 0) = Ioo 0 l ×ℂ Ioo (-w) 0 := by
    rw [interior_reProdIm, interior_Icc, interior_Icc]
  have hc : Convex ℝ (Icc 0 l ×ℂ Icc (-w) 0) :=
    ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)
  rw [boundary_rectangle hw hl hT h0 h1 h2 h3,
    Jordan.inside_frontier_of_convex hc (isCompact_Icc.reProdIm isCompact_Icc), hi]
  rw [hi, reProdIm_nonempty, nonempty_Ioo, nonempty_Ioo]
  exact ⟨hl, neg_lt_zero.2 hw⟩

/-- The polygon and the region that it bounds form the closed rectangle. -/
theorem inside_union_boundary_rectangle :
    Jordan.inside ((inscribed (rectangleLoop w l) T).boundary ℝ) ∪
      (inscribed (rectangleLoop w l) T).boundary ℝ = Icc 0 l ×ℂ Icc (-w) 0 := by
  rw [inside_rectangle hw hl hT h0 h1 h2 h3, boundary_rectangle hw hl hT h0 h1 h2 h3,
    ← interior_Icc, ← interior_Icc, ← interior_reProdIm, ← closure_eq_interior_union_frontier,
    (isClosed_Icc.reProdIm isClosed_Icc).closure_eq]

/-- **The rectangle is on the left** of the sides of the polygon. -/
theorem left_mem_inside_rectangle (i : Fin T.card) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    inscribed (rectangleLoop w l) T i + (1 / 2 + ε * I) *
      (inscribed (rectangleLoop w l) T (finRotate _ i) - inscribed (rectangleLoop w l) T i) ∈
        Jordan.inside ((inscribed (rectangleLoop w l) T).boundary ℝ) := by
  rw [inside_rectangle hw hl hT h0 h1 h2 h3,
    inscribed_finRotate h0 (fun t ht => (hT t ht).1) (rectangleLoop_end hw hl)]
  show ∀ᶠ ε : ℝ in 𝓝[>] 0, rectangleLoop w l (T.orderEmbOfFin rfl i) + (1 / 2 + ε * I) *
    (rectangleLoop w l _ - rectangleLoop w l (T.orderEmbOfFin rfl i)) ∈ _
  have ha := (hT _ (T.orderEmbOfFin_mem rfl i)).1
  have hab := lt_stopTime (fun t ht => (hT t ht).2) i
  have hb : stopTime T (w + l + (w + l)) i ≤ w + l + (w + l) :=
    (stopTime_mem T _ i).elim (fun h => (hT _ h).2.le) fun h => h.le
  have hside := side_cases h1 h2 h3 i (M := w + l + (w + l))
  generalize T.orderEmbOfFin rfl i = a at *
  generalize stopTime T (w + l + (w + l)) i = b at *
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hw hl) (sub_pos.2 hab))] with ε hε
  have hε0 : 0 < ε * (b - a) := mul_pos hε.1 (sub_pos.2 hab)
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 ((lt_div_iff₀ (sub_pos.2 hab)).1 hε.2)
  rcases hside with h | h | h | h
  · rw [rectangleLoop_left (hab.le.trans h), rectangleLoop_left h]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rw [rectangleLoop_bottom h.1 (hab.le.trans h.2), rectangleLoop_bottom (h.1.trans hab.le) h.2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rw [rectangleLoop_right hl h.1 (hab.le.trans h.2),
      rectangleLoop_right hl (h.1.trans hab.le) h.2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rw [rectangleLoop_top hw hl h, rectangleLoop_top hw hl (h.trans hab.le)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

end

end Published2.Polygon
