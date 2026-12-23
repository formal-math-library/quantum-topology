/-
Smoothings of planar words.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.SaddleWords

/-!
# Smoothings of planar words

A word without crossings has a smoothing: a diagram and a number of circles.

## Main results

* `FoamCat.exists_hasSmoothing_of_planar`: the smoothing.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {n : ℕ} {w : List PlanarPiece}

/-- Every planar word has a smoothing. -/
theorem exists_hasSmoothing_of_planar (k : Type) [CommRing k] (hf : Fits n w)
    (hc : wordCrossings w = 0) :
    ∃ (b : ℕ) (D : TemperleyLiebB.Diagram n b) (l : ℕ), HasSmoothing k n w D l := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨n, _, 0, HasSmoothing.nil n⟩
  | append_singleton w p ih =>
    obtain ⟨hf₁, hf₂, -⟩ := fits_append.1 hf
    simp only [wordCrossings_append, wordCrossings_cons, wordCrossings_nil, Nat.add_eq_zero_iff,
      and_true] at hc
    obtain ⟨b, D, l, hD⟩ := ih hf₁ hc.1
    rw [hD.wordAfter_eq] at hf₂
    rcases p with i | i | ⟨i, o⟩
    · simp only [place, ins] at hf₂
      exact ⟨_, _, _, hD.append (HasSmoothing.cup (show i ≤ b by omega))⟩
    · simp only [place, ins] at hf₂
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      exact ⟨_, _, _, hD.append (HasSmoothing.cap (show i ≤ b' by omega))⟩
    · simp [PlanarPiece.crossings] at hc

end FoamCat

end
