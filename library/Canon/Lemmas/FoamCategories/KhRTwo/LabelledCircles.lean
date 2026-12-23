/-
Circles of a resolution from labels on the segments of the diagram.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.FoamCategories.KhRTwo.Circles
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces

/-!
# Circles of a resolution from labels

Let the segments of an uncoloured diagram have labels such that two of them have one label exactly
when a resolution joins the points where they start.  Then the labels are the circles of the
resolution.

## Main definitions

* `Supplements.Joined`: the resolution joins the starts of two segments.
* `Supplements.pieceLabel`: the label of a piece.

## Main results

* `Supplements.isCircleMap_pieceLabel`: the labels are the circles.
-/

open GlFoam FoamCat.KhRTwo Relation
open FloerLinks.TraceMatching (pieceThickness_inr state_eq_zero_or_one)

namespace Supplements

variable {D : DrawnDiagram} {r : D.State} {C : Type*} {k : Fin D.numEdges → C}

/-- The segments that start at the corners of a crossing, in the order of the corners. -/
noncomputable def cornerSegment (D : DrawnDiagram) (c : Fin D.numCrossings) :
    Fin 4 → Fin D.numEdges :=
  ![D.strand (c, true), D.strand (c, false), D.succEdge (D.strand (c, true)),
    D.succEdge (D.strand (c, false))]

/-- The corner nearest to a point of a ladder. -/
def nearest : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3]

/-- The corner to which the ladder of the choice `s` joins a corner. -/
def partner (s : ℕ) : Fin 4 → Fin 4 := if s = 0 then ![3, 2, 1, 0] else ![1, 0, 3, 2]

/-- The resolution joins the starts of two segments, along a plain segment or at a crossing. -/
inductive Joined (r : D.State) : Fin D.numEdges → Fin D.numEdges → Prop
  | plain (e : Fin D.numEdges) (h : D.IsPlain e) : Joined r e (D.succEdge e)
  | crossing (c : Fin D.numCrossings) (i : Fin 4) :
      Joined r (cornerSegment D c i) (cornerSegment D c (partner (r c) i))

/-- The label of a piece: that of the segment that starts where it does or at the nearest
corner. -/
noncomputable def pieceLabel (k : Fin D.numEdges → C) : D.Piece → C :=
  Sum.elim k fun x => k (cornerSegment D x.1 (nearest (ladderSource x.2)))

/-- Where the segment at a corner starts. -/
theorem tail_cornerSegment (c : Fin D.numCrossings) (i : Fin 4) :
    D.tail (cornerSegment D c i) = D.node c (Fin.castLE (by omega) i) := by
  fin_cases i
  · rfl
  · rfl
  · exact D.tail_succEdge _
  · exact D.tail_succEdge _

/-- The segment starts at the point, or at the corner nearest to it. -/
inductive IsNear : ℝ × ℝ → Fin D.numEdges → Prop
  | tail (e : Fin D.numEdges) : IsNear (D.tail e) e
  | inner (c : Fin D.numCrossings) (i : Fin 8) (h : 4 ≤ i) :
      IsNear (D.node c i) (cornerSegment D c (nearest i))

/-- One segment is near a point. -/
theorem IsNear.unique {p : ℝ × ℝ} {e f : Fin D.numEdges} (h : IsNear p e) (h' : IsNear p f) :
    e = f := by
  rcases h with ⟨e⟩ | ⟨c, i, hi⟩
  · generalize hp : D.tail e = p at h'
    rcases h' with ⟨f⟩ | ⟨c, i, hi⟩
    · exact D.tail_injective hp
    · exact absurd hp.symm (D.inner_ne_end c hi e).1
  · generalize hp : D.node c i = p at h'
    rcases h' with ⟨f⟩ | ⟨c', i', hi'⟩
    · exact absurd hp (D.inner_ne_end c hi f).1
    · obtain ⟨rfl, rfl⟩ := D.inner_inj hi hp
      rfl

/-- The corner nearest to a point of a ladder is near it. -/
theorem isNear_node (c : Fin D.numCrossings) (i : Fin 8) :
    IsNear (D.node c i) (cornerSegment D c (nearest i)) := by
  by_cases hi : 4 ≤ i
  · exact .inner c i hi
  · have h : Fin.castLE (by omega) (nearest i) = i := by revert i; decide
    have := IsNear.tail (cornerSegment D c (nearest i))
    rwa [tail_cornerSegment, h] at this

/-- The ends of a thin piece of a ladder are at one corner or at corners that are joined. -/
theorem nearest_target {s : ℕ} (hs : s = 0 ∨ s = 1) {i : Fin 8} (h : ladderLabel 1 1 s i = 1) :
    nearest (ladderTarget i) = nearest (ladderSource i) ∨
      nearest (ladderTarget i) = partner s (nearest (ladderSource i)) := by
  rcases hs with rfl | rfl <;> revert i <;> decide

/-- The segments near the ends of a thin piece have its label. -/
theorem pieceLabel_eq (hu : D.IsUncoloured)
    (hk : ∀ e f, Joined r e f → k e = k f) {x : D.Piece} (hx : D.pieceThickness r x = 1) :
    (∃ e, IsNear (D.pieceTail x) e ∧ k e = pieceLabel k x) ∧
      ∃ e, IsNear (D.pieceHead x) e ∧ k e = pieceLabel k x := by
  rcases x with e | ⟨c, i⟩
  · have he := D.isPlain_of_present r (e := e) (by rw [hx]; exact one_ne_zero)
    refine ⟨⟨e, .tail e, rfl⟩, D.succEdge e, ?_, (hk _ _ (.plain e he)).symm⟩
    have := IsNear.tail (D.succEdge e)
    rwa [D.tail_succEdge] at this
  · refine ⟨⟨_, isNear_node c (ladderSource i), rfl⟩, _, isNear_node c (ladderTarget i), ?_⟩
    rw [pieceThickness_inr hu] at hx
    rcases nearest_target (state_eq_zero_or_one hu) hx with h | h
    · rw [h]; rfl
    · rw [h]; exact (hk _ _ (.crossing c _)).symm

/-- Thin segments through the two points are on one circle. -/
def IsLinked (r : D.State) (p q : ℝ × ℝ) : Prop :=
  ∀ e f : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1},
    e.1 ∈ (D.resolution r).segmentsThrough p → f.1 ∈ (D.resolution r).segmentsThrough q →
      EqvGen Touches e f

/-- The ends of a thin piece are linked. -/
theorem isLinked_piece {x : D.Piece} (hx : D.pieceThickness r x = 1) :
    IsLinked r (D.pieceTail x) (D.pieceHead x) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := ResolutionPieces.exists_segment D r x (by rw [hx]; exact one_ne_zero)
  have hg := PlaneWeb.mem_segmentsThrough.2 (.inl h₁)
  have hg' := PlaneWeb.mem_segmentsThrough.2 (.inr h₂)
  exact fun e f he hf => .trans _ ⟨g, h₃.trans hx⟩ _ (.rel _ _ ⟨_, he, hg⟩) (.rel _ _ ⟨_, hg', hf⟩)

theorem IsLinked.symm {p q : ℝ × ℝ} (h : IsLinked r p q) : IsLinked r q p :=
  fun e f he hf => (h f e hf he).symm

/-- Links are joined at a point where a thin piece starts or ends. -/
theorem IsLinked.trans {p q s : ℝ × ℝ} (h : IsLinked r p q) (h' : IsLinked r q s) {x : D.Piece}
    (hx : D.pieceThickness r x = 1) (hq : D.pieceTail x = q ∨ D.pieceHead x = q) :
    IsLinked r p s := by
  obtain ⟨g, h₁, h₂, h₃⟩ := ResolutionPieces.exists_segment D r x (by rw [hx]; exact one_ne_zero)
  have hg : g ∈ (D.resolution r).segmentsThrough q :=
    PlaneWeb.mem_segmentsThrough.2 (by rwa [h₁, h₂])
  exact fun e f he hf => .trans _ ⟨g, h₃.trans hx⟩ _ (h e _ he hg) (h' _ f hg hf)

/-- A point is linked to itself. -/
theorem isLinked_refl (p : ℝ × ℝ) : IsLinked r p p :=
  fun _ _ he hf => .rel _ _ ⟨_, he, hf⟩

/-- The points of a ladder are linked to the nearest corner, and the corners as it joins them. -/
theorem isLinked_node (hu : D.IsUncoloured) (c : Fin D.numCrossings) :
    (∀ i, IsLinked r (D.node c i) (D.tail (cornerSegment D c (nearest i)))) ∧
      ∀ i, IsLinked r (D.tail (cornerSegment D c i))
        (D.tail (cornerSegment D c (partner (r c) i))) := by
  simp only [tail_cornerSegment]
  have ht : ∀ i : Fin 8, ladderLabel 1 1 (r c) i = 1 → D.pieceThickness r (.inr (c, i)) = 1 :=
    fun i hi => by rw [pieceThickness_inr hu]; exact hi
  have key : ∀ i : Fin 8, ladderLabel 1 1 (r c) i = 1 →
      IsLinked r (D.node c (ladderSource i)) (D.node c (ladderTarget i)) := fun i hi =>
    isLinked_piece (x := .inr (c, i)) (ht i hi)
  have h₀ : IsLinked r (D.node c 0) (D.node c 4) := key 0 rfl
  have h₁ : IsLinked r (D.node c 1) (D.node c 5) := key 1 rfl
  have h₆ : IsLinked r (D.node c 6) (D.node c 2) := key 6 rfl
  have h₇ : IsLinked r (D.node c 7) (D.node c 3) := key 7 rfl
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [isLinked_refl _, isLinked_refl _, isLinked_refl _, isLinked_refl _, h₀.symm, h₁.symm,
      h₆, h₇]
  · rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h
    · have h₂ : IsLinked r (D.node c 4) (D.node c 7) := key 2 (by rw [h]; rfl)
      have h₃ : IsLinked r (D.node c 5) (D.node c 6) := key 3 (by rw [h]; rfl)
      have a := (h₀.trans h₂ (ht 0 rfl) (.inr rfl)).trans h₇ (ht 7 rfl) (.inl rfl)
      have b := (h₁.trans h₃ (ht 1 rfl) (.inr rfl)).trans h₆ (ht 6 rfl) (.inl rfl)
      rw [h]
      fin_cases i
      exacts [a, b, b.symm, a.symm]
    · have h₄ : IsLinked r (D.node c 5) (D.node c 4) := key 4 (by rw [h]; rfl)
      have h₅ : IsLinked r (D.node c 7) (D.node c 6) := key 5 (by rw [h]; rfl)
      have a := (h₀.trans h₄.symm (ht 0 rfl) (.inr rfl)).trans h₁.symm (ht 1 rfl) (.inr rfl)
      have b := (h₆.symm.trans h₅.symm (ht 6 rfl) (.inl rfl)).trans h₇ (ht 7 rfl) (.inl rfl)
      rw [h]
      fin_cases i
      exacts [a, a.symm, b, b.symm]

/-- A thin piece starts where a segment of the diagram does. -/
theorem exists_thin (hu : D.IsUncoloured) (e : Fin D.numEdges) :
    ∃ x, D.pieceThickness r x = 1 ∧ D.pieceTail x = D.tail e := by
  by_cases he : D.IsPlain e
  · exact ⟨.inl e, by simp [DrawnDiagram.pieceThickness, he, hu e], rfl⟩
  · obtain ⟨⟨c, l⟩, rfl⟩ := D.not_isPlain_iff.1 he
    cases l
    · exact ⟨.inr (c, 1), by rw [pieceThickness_inr hu]; rfl, rfl⟩
    · exact ⟨.inr (c, 0), by rw [pieceThickness_inr hu]; rfl, rfl⟩

/-- Segments whose starts are joined have linked starts. -/
theorem isLinked_of_joined (hu : D.IsUncoloured) {e f : Fin D.numEdges}
    (h : EqvGen (Joined r) e f) : IsLinked r (D.tail e) (D.tail f) := by
  induction h with
  | rel e f h =>
    rcases h with ⟨e, he⟩ | ⟨c, i⟩
    · rw [D.tail_succEdge]
      exact isLinked_piece (x := .inl e) (by simp [DrawnDiagram.pieceThickness, he, hu e])
    · exact (isLinked_node hu c).2 i
  | refl e => exact isLinked_refl _
  | symm e f _ ih => exact ih.symm
  | trans e f g _ _ ih ih' =>
    obtain ⟨x, hx, h⟩ := exists_thin (r := r) hu f
    exact ih.trans ih' hx (.inl h)

/-- **The labels are the circles of the resolution**, if two segments have one label exactly when
the resolution joins their starts. -/
theorem isCircleMap_pieceLabel (hu : D.IsUncoloured) (hs : Function.Surjective k)
    (hk : ∀ e f, k e = k f ↔ EqvGen (Joined r) e f) :
    IsCircleMap (Γ := D.resolution r) fun e => pieceLabel k (D.pieceAt r e.1) := by
  have hk' : ∀ e f, Joined r e f → k e = k f := fun e f h => (hk e f).2 (.rel _ _ h)
  have hat : ∀ (e : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1})
      {p : ℝ × ℝ}, e.1 ∈ (D.resolution r).segmentsThrough p →
        ∃ f, IsNear p f ∧ k f = pieceLabel k (D.pieceAt r e.1) := fun e p hp => by
    obtain ⟨h₁, h₂⟩ := pieceLabel_eq hu hk' (x := D.pieceAt r e.1) e.2
    rcases PlaneWeb.mem_segmentsThrough.1 hp with rfl | rfl
    exacts [h₁, h₂]
  refine ⟨fun a => ?_, fun e f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := hs a
    obtain ⟨x, hx, h⟩ := exists_thin (r := r) hu e
    obtain ⟨i, h₁, -, h₃⟩ := ResolutionPieces.exists_segment D r x (by rw [hx]; exact one_ne_zero)
    obtain ⟨f, hf, hfk⟩ := hat ⟨i, h₃.trans hx⟩ (p := D.tail e)
      (PlaneWeb.mem_segmentsThrough.2 (.inl (h₁.trans h)))
    exact ⟨⟨i, h₃.trans hx⟩, hfk.symm.trans (by rw [hf.unique (.tail e)])⟩
  · have key : ∀ x : D.Piece, ∃ e₀, IsLinked r (D.pieceTail x) (D.tail e₀) ∧
        pieceLabel k x = k e₀ := fun x => by
      rcases x with e₀ | ⟨c, j⟩
      · exact ⟨e₀, isLinked_refl _, rfl⟩
      · exact ⟨_, (isLinked_node hu c).1 _, rfl⟩
    obtain ⟨e₀, he, he'⟩ := key (D.pieceAt r e.1)
    obtain ⟨f₀, hf, hf'⟩ := key (D.pieceAt r f.1)
    obtain ⟨x, hx, hxe⟩ := exists_thin (r := r) hu e₀
    obtain ⟨y, hy, hyf⟩ := exists_thin (r := r) hu f₀
    exact (he.trans (isLinked_of_joined hu ((hk e₀ f₀).1 (he'.symm.trans (h.trans hf')))) hx
      (.inl hxe)).trans hf.symm hy (.inl hyf) e f (PlaneWeb.mem_segmentsThrough.2 (.inl rfl))
      (PlaneWeb.mem_segmentsThrough.2 (.inl rfl))
  · induction h with
    | rel e f h =>
      obtain ⟨p, he, hf⟩ := h
      obtain ⟨e₀, he₀, he'⟩ := hat e he
      obtain ⟨f₀, hf₀, hf'⟩ := hat f hf
      rw [← he', ← hf', he₀.unique hf₀]
    | refl e => rfl
    | symm e f _ ih => exact ih.symm
    | trans e f g _ _ ih ih' => exact ih.trans ih'

end Supplements
