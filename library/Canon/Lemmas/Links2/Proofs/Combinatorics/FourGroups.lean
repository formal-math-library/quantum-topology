/-
Crossingless pairings of four groups of points on a circle.
-/
import Canon.Lemmas.Combinatorics.FourGroupPairing
import Canon.Published2.NoncrossingChords
import Mathlib.Order.Circular.ZMod

/-!
# Crossingless pairings of four groups of points

The proofs number four groups of points on a circle by their places and say that a pairing is
crossingless when no two of its pairs interlace.  The chords between paired points are then a
noncrossing family of chords, and conversely.

## Main results

* `Published2.Links.FourGroups.crossingless_iff`: the two notions agree.
-/

namespace Published2.Links.FourGroups

open _root_.FourGroups (pos pos_lt Crossingless)

variable {N : ℕ}

/-- The place of a point on the circle, as a number below `4 N`. -/
def place (x : ZMod 4 × Fin N) : Fin (4 * N) :=
  ⟨pos x, pos_lt x⟩

/-- A pairing `π` of four groups of points on a circle is crossingless in the sense of
`FourGroups.Crossingless` exactly when the chords between paired points are officially noncrossing.
This holds for every involution `π`. -/
theorem crossingless_iff {π : ZMod 4 × Fin N → ZMod 4 × Fin N} (hπ : ∀ x, π (π x) = x) :
    Crossingless π ↔ NoncrossingChords.IsNoncrossing fun x => s(place x, place (π x)) := by
  constructor
  · intro h i j a b x y h1 h2 h3 h4
    obtain ⟨i, rfl, rfl⟩ : ∃ i, place i = a ∧ place (π i) = b := by
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨i, rfl, rfl⟩, ⟨π i, rfl, by rw [hπ]⟩]
    obtain ⟨j, rfl, rfl⟩ : ∃ j, place j = x ∧ place (π j) = y := by
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨j, rfl, rfl⟩, ⟨π j, rfl, by rw [hπ]⟩]
    have H : ∀ x y, pos x < pos y → pos y < pos (π x) → ¬ pos (π x) < pos (π y) := h
    have e1 := H i j
    have e2 := H i (π j)
    have e3 := H (π i) j
    have e4 := H (π i) (π j)
    have e5 := H j i
    have e6 := H j (π i)
    have e7 := H (π j) i
    have e8 := H (π j) (π i)
    simp only [hπ] at e2 e3 e4 e6 e7 e8
    rw [Fin.sbtw_iff] at h3 h4
    simp only [place, Fin.mk_lt_mk] at h3 h4
    omega
  · intro h x y h1 h2 h3
    exact h x y _ _ _ _ rfl rfl (Or.inl ⟨h1, h2⟩) (Or.inr (Or.inr ⟨h1.trans h2, h3⟩))

end Published2.Links.FourGroups
