/-
Dots move along a strand past the crossings that are not marked.
-/
import Canon.Lemmas.FloerLinks.Sweep.LocalStep
import Canon.Lemmas.FloerLinks.Sweep.MarkedStep

/-!
# Dots along strands

Where a piece of thickness one ends and the next begins their dots are equal, and at a crossing
that is not marked the dots before and after it differ by the boundary of a marked homotopy.  So a
dot slides to every piece joined to it by such passages.

* `FloerLinks.Sweep.IsPassage`: one passage along a strand.
* `FloerLinks.Sweep.slidesTo_of_passages`: dots slide along chains of passages.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram} {α : Type*} {m : α → Fin D.numCrossings}

/-- Sliding along the identity reads backwards. -/
theorem slidesTo_one_symm {w w' : Coloured N D → RatFunInt N}
    (h : SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1 w w') :
    SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1 w' w := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨-H, ⟨fun x y hne => hH.degree x y fun h0 => hne (by rw [Matrix.neg_apply, h0, neg_zero]),
    fun x y hne => hH.mark x y fun h0 => hne (by rw [Matrix.neg_apply, h0, neg_zero])⟩, ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul] at e ⊢
  rw [e, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, add_neg_cancel_right]

/-- The piece `q` follows `p` at a point between them, or lies beyond a crossing that is not
marked. -/
inductive IsPassage (m : α → Fin D.numCrossings) : D.Piece → D.Piece → Prop
  /-- Two pieces of thickness one at a point of the diagram. -/
  | meet {p q : D.Piece} {e : Fin D.numEdges} (hp : IsThinPiece D p) (hq : IsThinPiece D q)
      (hpe : D.pieceHead p = D.head e) (hqe : D.pieceTail q = D.head e) : IsPassage m p q
  /-- The strand that enters a crossing on the left. -/
  | left {c : Fin D.numCrossings} (hc : ∀ a, m a ≠ c) : IsPassage m (.inr (c, 0)) (.inr (c, 6))
  /-- The strand that enters a crossing on the right. -/
  | right {c : Fin D.numCrossings} (hc : ∀ a, m a ≠ c) : IsPassage m (.inr (c, 1)) (.inr (c, 7))

/-- A dot slides through a passage. -/
theorem slidesTo_of_passage (hD : D.IsUncoloured) {p q : D.Piece} (h : IsPassage m p q) :
    SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1
      (fun x => dotValue x p) fun x => dotValue x q := by
  cases h with
  | meet hp hq hpe hqe =>
    refine slidesTo_of_agree fun x y hne => ?_
    obtain rfl : x = y := by_contra fun h' => hne (Matrix.one_apply_ne h')
    show dotValue x p = dotValue x q
    rw [dotValue, dotValue, (isPieceColouring_pigments x).eq_of_meet
      (D.isThinning_pieceThickness x.1) (by rw [hp x.1]; omega) (by rw [hq x.1]; omega) hpe hqe]
  | left hc => exact slidesTo_left hD hc
  | right hc => exact slidesTo_right hD hc

/-- **Dots slide along strands.** -/
theorem slidesTo_of_passages (hD : D.IsUncoloured) {p q : D.Piece}
    (h : Relation.EqvGen (IsPassage m) p q) :
    SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1
      (fun x => dotValue x p) fun x => dotValue x q := by
  induction h with
  | rel p q h => exact slidesTo_of_passage hD h
  | refl p =>
    exact slidesTo_of_agree fun x y hne => by
      obtain rfl : x = y := by_contra fun h' => hne (Matrix.one_apply_ne h')
      rfl
  | symm p q _ ih => exact slidesTo_one_symm ih
  | trans p q r _ _ ih ih' =>
    have e := ih.trans isMarkedMap_one isMarkedMap_one ih'
    rwa [Matrix.one_mul] at e

end FloerLinks.Sweep
