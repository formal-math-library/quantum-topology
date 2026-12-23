import Canon.FareySet.Basic
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Crossings

/-!
# Crossing chords of a linear order are crossing pairs of its cyclic order

`Canon.ChordCalculus.Crosses` says of two pairs of points of a line that their ends interleave;
`FareySet.Crosses` says of two pairs of points of a cyclically ordered set that they are linked. In
the cyclic order of a line they are the same relation on chords without a common end. Of two chords
with a common end the first relation may hold, the second never does.

## Main results

* `Published3.Links.fareySet_crosses_iff`: the comparison for all pairs of chords.
* `Published3.Links.chordCalculus_crosses_iff`: the two relations agree on chords without a common
  end.
-/

namespace Published3.Links

attribute [local instance] LinearOrder.toCircularOrder

variable {α : Type*} [LinearOrder α]

/-- Two chords of a line are linked in its cyclic order exactly when their ends interleave and they
have no end in common. -/
theorem fareySet_crosses_iff (x y : α × α) :
    FareySet.Crosses s(x.1, x.2) s(y.1, y.2) ↔
      Canon.ChordCalculus.Crosses x y ∧ x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2 := by
  have h (a b c : α) : sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b := Iff.rfl
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have key : FareySet.Crosses s(a, b) s(c, d) ↔
      (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a) := by
    constructor
    · rintro ⟨a', b', c', d', hs, ht, h₁, h₂⟩
      rw [Sym2.eq_iff] at hs ht
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs <;> obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ht
      exacts [.inl ⟨h₁, h₂⟩, .inr ⟨h₁, h₂⟩, .inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      exacts [⟨a, b, c, d, rfl, rfl, h₁, h₂⟩, ⟨a, b, d, c, rfl, Sym2.eq_swap, h₁, h₂⟩]
  rw [key]
  simp only [h, Canon.ChordCalculus.Crosses, Canon.ChordCalculus.Between]
  grind

/-- **Crossing chords.** For chords of a line without a common end, interleaved ends are the same
as linked pairs in the cyclic order of the line. -/
theorem chordCalculus_crosses_iff {x y : α × α} (h₁ : x.1 ≠ y.1) (h₂ : x.1 ≠ y.2)
    (h₃ : x.2 ≠ y.1) (h₄ : x.2 ≠ y.2) :
    Canon.ChordCalculus.Crosses x y ↔ FareySet.Crosses s(x.1, x.2) s(y.1, y.2) := by
  simp [fareySet_crosses_iff, h₁, h₂, h₃, h₄]

end Published3.Links
