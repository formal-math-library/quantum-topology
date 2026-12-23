/-
The moves of doubly pointed diagrams in the proofs and the official moves.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain

/-!
# Moves of doubly pointed diagrams

The official Heegaard moves, `FloerAnalysis.PointedDiagram.IsMove`, are between diagrams with
basepoints and a set of further points which the moves respect.  The moves of doubly pointed
diagrams in the proofs are the official moves with the second basepoint as the only further point,
and these are all the official moves from a doubly pointed diagram.

## Main statements

* `Published2.Links.DoublyPointed.isMove_iff`: the moves of the proofs are official moves.
* `Published2.Links.DoublyPointed.isMove_diagram_iff`: every official move from a doubly pointed
  diagram leads to a doubly pointed diagram and is a move of the proofs.
-/

open FloerAnalysis

namespace Published2.Links.DoublyPointed

/-- **The moves between two doubly pointed diagrams** are the official moves that respect the
second basepoint. -/
theorem isMove_iff (P Q : FloerAnalysis.DoublyPointed) :
    P.IsMove Q ↔ PointedDiagram.IsMove P.D {P.z} Q.D {Q.z} :=
  Iff.rfl

/-- **The official moves from a doubly pointed diagram**, to any diagram `E` with any set `s` of
further points, are the moves of the proofs: `E` has one basepoint and `s` has one point. -/
theorem isMove_diagram_iff (P : FloerAnalysis.DoublyPointed) (E : PointedDiagram)
    (s : Set E.Surface) : PointedDiagram.IsMove P.D {P.z} E s ↔
      ∃ Q, P.IsMove Q ∧ (⟨Q.D, {Q.z}⟩ : Σ E : PointedDiagram, Set E.Surface) = ⟨E, s⟩ := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := P.exists_of_isMove h
    refine ⟨Q, ?_, hQ⟩
    have : ∀ R : Σ E : PointedDiagram, Set E.Surface, R = ⟨E, s⟩ →
        PointedDiagram.IsMove P.D {P.z} R.1 R.2 := by
      rintro _ rfl
      exact h
    exact this _ hQ
  · rintro ⟨Q, h, hQ⟩
    cases hQ
    exact h

end Published2.Links.DoublyPointed
