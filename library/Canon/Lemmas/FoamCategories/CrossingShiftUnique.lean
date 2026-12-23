/-
The shifts of crossings are determined by those of strands with one direction.
-/
import Canon.FoamCategories.LinkDiagram

/-!
# The shifts of the complexes of crossings

The source gives the shift of a crossing whose strands have one direction.  A cup turns such a
crossing into one of strands with opposite directions, whose complex is to live in the same
degrees.  This determines all shifts.

## Main results

* `FoamCat.eq_crossingShift_iff`
-/

namespace FoamCat

variable {n : ℕ}

/-- **The shift of crossings is the only one** that is `± min a b` on strands of one direction and
for which a crossing turned by a cup keeps the degrees of its complex, which has
`min (min a b) (n - max a b) + 1` terms for the labels `a` and `b`. -/
theorem eq_crossingShift_iff (t : Strand n → Strand n → Bool → ℤ) :
    t = crossingShift ↔
      (∀ x y over, x.forward = y.forward →
        t x y over = strandCrossingSign x y over * (min x.colour y.colour : ℕ)) ∧
      ∀ x y over, t y.reverse x (!over) = t x y over +
        (if over then 1 else -1) *
          min (min (x.label : ℤ) y.label) (n - max (x.label : ℤ) y.label) := by
  have hturn (x y : Strand n) (over : Bool) : crossingShift y.reverse x (!over) =
      crossingShift x y over + (if over then 1 else -1) *
        min (min (x.label : ℤ) y.label) (n - max (x.label : ℤ) y.label) := by
    obtain ⟨a, _, _, u⟩ := x
    obtain ⟨b, _, _, v⟩ := y
    cases u <;> cases v <;> cases over <;>
      simp [crossingShift, strandCrossingSign, Strand.label, Strand.reverse] <;> omega
  constructor
  · rintro rfl
    exact ⟨fun x y over h => by rw [crossingShift, if_pos h], hturn⟩
  · rintro ⟨h₁, h₂⟩
    funext x y over
    by_cases h : x.forward = y.forward
    · rw [h₁ x y over h, crossingShift, if_pos h]
    · have hf : y.forward = x.reverse.forward := by
        rw [Strand.reverse_forward, Bool.eq_not]
        exact Ne.symm h
      have e₁ := h₂ y x.reverse !over
      have e₂ := hturn y x.reverse !over
      rw [Strand.reverse_reverse, Bool.not_not] at e₁ e₂
      rw [e₁, e₂, h₁ _ _ _ hf, crossingShift, if_pos hf]

end FoamCat
