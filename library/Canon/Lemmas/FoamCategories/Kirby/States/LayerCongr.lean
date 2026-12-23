/-
Blocks whose words through the segments agree up to moves.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerNormal

/-!
# Normal forms up to moves

The normal form of a block follows moves of the words through its segments.  So two blocks whose
words through the segments agree up to moves move into each other.

## Main results

* `FoamCat.SideMove.layerNormal`: the normal forms.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {l : TangleLayer r}

/-- Moves of one bundle, changed alike. -/
theorem SideMove.modify {f : ℕ × List PlanarPiece → ℕ × List PlanarPiece}
    (hf : ∀ z z' : ℕ × List PlanarPiece, z'.1 = z.1 → WordMove z.1 z.2 z'.2 →
      (f z').1 = (f z).1 ∧ WordMove (f z).1 (f z).2 (f z').2) :
    ∀ {T T' : List (ℕ × List PlanarPiece)} (p : ℕ), SideMove T T' →
      SideMove (T.modify p f) (T'.modify p f)
  | [], [], p, _ => by simp
  | _ :: _, _ :: _, 0, .cons ⟨e, m⟩ hs => .cons (hf _ _ e m) hs
  | _ :: _, _ :: _, p + 1, .cons h hs => .cons h (SideMove.modify hf p hs)

/-- **The normal form follows moves** of the words through the segments. -/
theorem SideMove.layerNormal {T T' : List (ℕ × List PlanarPiece)} (h : SideMove T T')
    (hT' : IsSide T') :
    WordMove (normalBottom l T) (layerNormal l T) (FoamCat.layerNormal l T') := by
  have hs := isSide_normalPieces (l := l) hT'
  have hn : normalCrossings l T' = normalCrossings l T := by
    simp only [normalCrossings, h.tops_eq.2]
  simp only [FoamCat.layerNormal, hn]
  refine (sideWord_congr hs ?_).append _
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · exact h.modify (fun z z' e m => ⟨by simp only [e, m.wordAfter_eq],
      by simp only [e, m.wordAfter_eq]; exact (m.pad _).append _⟩) _
  · exact h.modify (fun z z' e m => ⟨rfl, by
      simp only [e]
      refine WordMove.append_left (fits_nestedCups _).1 ?_
      rw [(fits_nestedCups _).2, Nat.two_mul]
      exact m.pad _⟩) _
  · exact h

end FoamCat
