import Canon.Lemmas.Links3.Proofs.Khovanov.OddSigns
import Canon.Published3.Khovanov.OddFaceSign

/-!
# The signs prescribed for the faces of the odd Khovanov cube

The proofs read the product of the signs around a square face from the circles through the under
darts at the tails of the two arrows. It is the official sign, which is given by the type of the
face.

## Main results

* `Published3.Links.squareSign_eq_oddFaceSign`: the two signs agree for all arrows, faces and
  conventions.
* `Published3.Links.exists_squareSign_eq_oddFaceSign`: every choice of under darts comes from
  official arrows.
-/

open Diagram KhovanovOdd OddKhovanov

namespace Published3.Links

variable {D : PD}

/-- **Signs of faces.** For the under darts at the tails of official arrows, turned a quarter turn,
the sign that the proofs prescribe for a face is the official one, for both conventions. -/
theorem squareSign_eq_oddFaceSign (a : Arrows D) (y : Bool) (f : Face D) :
    squareSign D (underTail a) y f.source f.fst f.snd = (oddFaceSign a y f : ℤ) := by
  unfold oddFaceSign
  by_cases h : IsTypeA a f ∨ (if y then IsTypeY a f else IsTypeX a f)
  · rw [if_pos h]
    exact squareSign_eq_one_of a y f h
  · rw [if_neg h]
    refine squareSign_eq_neg_one_of a y f ?_
    rcases (face_type a f).1 with ht | ht | ht | ht
    · exact absurd (Or.inl ht) h
    · exact Or.inl ht
    · cases y
      · exact absurd (Or.inr ht) h
      · exact Or.inr ht
    · cases y
      · exact Or.inr ht
      · exact absurd (Or.inr ht) h

/-- The proofs give the arrows by an under dart at every crossing. For every such choice there is
exactly one system of official arrows with these under darts, and the signs of all faces agree. -/
theorem exists_squareSign_eq_oddFaceSign (k : D.Crossing → ZMod 4)
    (hk : ∀ c, D.isOver (c, k c) = false) :
    ∃! a : Arrows D, underTail a = k ∧ ∀ (y : Bool) (f : Face D),
      squareSign D k y f.source f.fst f.snd = (oddFaceSign a y f : ℤ) := by
  obtain ⟨a, rfl, ha⟩ := OddSigns.existsUnique_underTail k hk
  exact ⟨a, ⟨rfl, squareSign_eq_oddFaceSign a⟩, fun b hb => ha b hb.1⟩

end Published3.Links
