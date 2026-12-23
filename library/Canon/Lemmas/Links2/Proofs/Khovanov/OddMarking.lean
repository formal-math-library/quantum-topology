import Canon.Khovanov.Odd.EdgeMap
import Canon.Lemmas.Khovanov.Odd.LensLevels

/-!
# Marks at the crossings and arrows at the crossings

The invariance of odd Khovanov homology under the second Reidemeister move works with two marked
arcs at every crossing, which lie on opposite darts. These are the ends of the official arrows,
before or after their quarter turn.
-/

namespace Published2.Links.Khovanov

open Diagram

variable (D : PD)

/-- Two marked arcs at every crossing of a diagram are a marking if and only if there is an official
choice of arrows such that at every crossing the first mark is at the tail and the second one at the
head, either of the arrow or of the arrow turned by a quarter. -/
theorem isMarking_iff_exists_arrows (p q : D.Crossing → D.Edge) :
    KhovanovOdd.Lens.IsMarking D p q ↔ ∃ a : OddKhovanov.Arrows D, ∀ c,
      (p c = D.edgeOf (a.tail c) ∧ q c = D.edgeOf (a.head c)) ∨
        (p c = D.edgeOf (a.turnedTail c) ∧ q c = D.edgeOf (a.turnedHead c)) := by
  have key : ∀ c, (∃ i : ZMod 4, p c = D.edgeOf (c, i) ∧ q c = D.edgeOf (c, i + 2)) ↔
      ∃ b : Bool, (p c = D.edgeOf (c, if b then 2 else 0) ∧
        q c = D.edgeOf (c, if b then 0 else 2)) ∨
          (p c = D.edgeOf (c, (if b then 2 else 0) + 1) ∧
            q c = D.edgeOf (c, (if b then 0 else 2) + 1)) := by
    intro c
    constructor
    · rintro ⟨i, hp, hq⟩
      have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases cases4 i with rfl | rfl | rfl | rfl
      · exact ⟨false, Or.inl ⟨hp, hq⟩⟩
      · exact ⟨false, Or.inr ⟨hp, hq⟩⟩
      · exact ⟨true, Or.inl ⟨hp, hq⟩⟩
      · exact ⟨true, Or.inr ⟨hp, hq⟩⟩
    · rintro ⟨b, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ <;> cases b
      · exact ⟨0, hp, hq⟩
      · exact ⟨2, hp, hq⟩
      · exact ⟨1, hp, hq⟩
      · exact ⟨3, hp, hq⟩
  exact (forall_congr' key).trans Classical.skolem

end Published2.Links.Khovanov
