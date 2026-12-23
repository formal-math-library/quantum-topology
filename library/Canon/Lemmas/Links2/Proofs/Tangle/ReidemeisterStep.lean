/-
Steps between plane diagrams of tangles and the official Reidemeister moves.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.TriplePointMove
import Canon.Tangle.ReidemeisterMove

/-!
# Steps between plane diagrams of tangles

A step of the proofs is an isotopy of diagrams or a Reidemeister move in a round disc.  The official
Reidemeister moves take place in a rectangle, and isotopies are not among them.  Otherwise the moves
are the same, except that a triple point move of the proofs keeps the directions of the strands.

## Main definitions and results

* `Published2.Links.TangleBox.MoveOver`: the official Reidemeister moves over any region.
* `Published2.Links.TangleBox.isReidemeisterStep_iff`: a step is an isotopy or such a move over a
  round disc.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- The official Reidemeister moves over a region `K` with inner part `U`, where the strands of a
triple point move are to satisfy the condition `P`. -/
def MoveOver (K U : Set (ℝ × ℝ)) {a c a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c')
    (P : (ℝ → ℝ × ℝ × ℝ) → (ℝ → ℝ × ℝ × ℝ) → Prop) : Prop :=
  (∃ positive, AddsCurlOver K U positive T T' ∨ AddsCurlOver K U positive T' T) ∨
    (AddsBigonOver K U T T' ∨ AddsBigonOver K U T' T) ∨
      ∃ α α', TripleOver K U T T' α α' ∧ ∀ j, P (α j) (α' j)

/-- The official Reidemeister moves are those over a rectangle. -/
theorem isReidemeisterMove_iff {a c : ℕ} {T T' : TangleB a c} : T.IsReidemeisterMove T' ↔
    ∃ p q, MoveOver (TangleB.rect p q) (TangleB.openRect p q) T T' fun _ _ => True := by
  simp only [TangleB.IsReidemeisterMove, TangleB.IsCurlMove, TangleB.IsTangencyMove, addsCurl_iff,
    addsBigon_iff, isTriplePointMove_iff_tripleOver, MoveOver, implies_true, and_true]
  constructor
  · rintro (⟨e, ⟨p, q, h⟩ | ⟨p, q, h⟩⟩ | (⟨p, q, h⟩ | ⟨p, q, h⟩) | ⟨p, q, h⟩)
    exacts [⟨p, q, .inl ⟨e, .inl h⟩⟩, ⟨p, q, .inl ⟨e, .inr h⟩⟩, ⟨p, q, .inr (.inl (.inl h))⟩,
      ⟨p, q, .inr (.inl (.inr h))⟩, ⟨p, q, .inr (.inr h)⟩]
  · rintro ⟨p, q, ⟨e, h | h⟩ | (h | h) | h⟩
    exacts [.inl ⟨e, .inl ⟨p, q, h⟩⟩, .inl ⟨e, .inr ⟨p, q, h⟩⟩, .inr (.inl (.inl ⟨p, q, h⟩)),
      .inr (.inl (.inr ⟨p, q, h⟩)), .inr (.inr ⟨p, q, h⟩)]

variable {n m : ℕ} {T T' : Tangle n m}

/-- A step of the proofs is an isotopy of diagrams, or an official Reidemeister move over a round
disc which, if it is a triple point move, keeps the directions of the strands. -/
theorem isReidemeisterStep_iff : T.IsReidemeisterStep T' ↔ T.IsGeneric ∧ T'.IsGeneric ∧
    (T.IsDiagramIsotopic T' ∨ ∃ (s w b : ℝ) (h : Fits T s w b) (h' : Fits T' s w b) (z : ℝ × ℝ)
      (r : ℝ), 0 < r ∧ MoveOver (disc z r) (openDisc z r) (box T h) (box T' h')
        fun α α' => Follows (box T h) α ↔ Follows (box T' h') α') := by
  rw [Tangle.IsReidemeisterStep, isCurlMove_iff, isCurlMove_iff, isTangencyMove_iff,
    isTangencyMove_iff, isTriplePointMove_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro (⟨s, w, b, h, h', e, z, r, hr, H⟩ | ⟨s, w, b, h', h, e, z, r, hr, H⟩ |
      ⟨s, w, b, h, h', z, r, hr, H⟩ | ⟨s, w, b, h', h, z, r, hr, H⟩ |
      ⟨s, w, b, h, h', z, r, α, α', hr, H⟩) <;> refine ⟨s, w, b, h, h', z, r, hr, ?_⟩
    exacts [.inl ⟨e, .inl H⟩, .inl ⟨e, .inr H⟩, .inr (.inl (.inl H)), .inr (.inl (.inr H)),
      .inr (.inr ⟨α, α', H⟩)]
  · rintro ⟨s, w, b, h, h', z, r, hr, ⟨e, H | H⟩ | (H | H) | ⟨α, α', H⟩⟩
    exacts [.inl ⟨s, w, b, h, h', e, z, r, hr, H⟩, .inr (.inl ⟨s, w, b, h', h, e, z, r, hr, H⟩),
      .inr (.inr (.inl ⟨s, w, b, h, h', z, r, hr, H⟩)),
      .inr (.inr (.inr (.inl ⟨s, w, b, h', h, z, r, hr, H⟩))),
      .inr (.inr (.inr (.inr ⟨s, w, b, h, h', z, r, α, α', hr, H⟩)))]

end Published2.Links.TangleBox
