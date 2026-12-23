/-
The legs on a foot, in the coordinates of a tube.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.PushLayers

/-!
# Legs in a tube

The strands on a foot lie in a tube that starts at this foot.

## Main definitions

* `FurtherNotions.KirbySlideOff.crossSection`: the cross-section of the tube.
* `FurtherNotions.KirbySlideOff.tubeLegs`: the strands in the tube.
-/

open Set
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {n : ℕ} {ε r w : ℝ}

/-- The cross-section of the tubes. -/
def crossSection (w : ℝ) : Set (ℝ × ℝ) :=
  {x | |x.1| < w ∧ |x.2| < 1 / 3}

/-- The legs on the right foot of a standing 1-handle, in the coordinates of a tube, up to the
length `r`. -/
def tubeLegs (n : ℕ) (ε r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | q.2 ∈ Ioo 0 r ∧ |q.1.2| ≤ ε * spread q.2 ∧ ∃ j < n, q.1.1 = offset n j * spread q.2}

/-- The legs in the tube lie over its cross-section, between the lengths `-3 / 8` and `r`. -/
theorem tubeLegs_subset (hw : 1 / 4 < w) (hε : ε ≤ 1 / 4) :
    tubeLegs n ε r ⊆ crossSection w ×ˢ Ioo (-3 / 8) r := by
  rintro q ⟨h1, h2, j, hj, h3⟩
  have h4 := abs_foot_mul_lt false (abs_offset_lt hj) h1.1
  simp only [Bool.false_eq_true, if_false, one_mul] at h4
  have h5 := spread_pos h1.1
  have h6 := spread_le_one q.2
  refine ⟨⟨?_, ?_⟩, by linarith [h1.1], h1.2⟩
  · rw [h3]
    linarith
  · nlinarith

/-- Away from the foot the strands are straight. -/
theorem tubeLegs_eq (hr : 1 / 2 < r) :
    tubeLegs n ε (1 / 2) ∪ legSection n ε ×ˢ Ico (1 / 2) r = tubeLegs n ε r := by
  have key : ∀ q : (ℝ × ℝ) × ℝ, 1 / 2 ≤ q.2 → (q.1 ∈ legSection n ε ↔
      |q.1.2| ≤ ε * spread q.2 ∧ ∃ j < n, q.1.1 = offset n j * spread q.2) := fun q hq => by
    rw [spread_of_ge (by linarith), mul_one]
    simp only [mul_one]
    rfl
  ext q
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1.1, h1.2.trans hr⟩, h2⟩
    · exact ⟨⟨by linarith [h2.1], h2.2⟩, (key q h2.1).1 h1⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge q.2 (1 / 2) with h3 | h3
    · exact Or.inl ⟨⟨h1.1, h3⟩, h2⟩
    · exact Or.inr ⟨(key q h3).2 h2, h3, h1.2⟩

end FurtherNotions.KirbySlideOff
