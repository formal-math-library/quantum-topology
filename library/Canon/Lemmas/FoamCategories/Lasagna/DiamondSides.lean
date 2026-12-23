/-
The sides of the unit diamond.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DiamondWeb
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle

/-!
# The sides of the unit diamond

A point of the plane lies in the quadrant of some side of the unit diamond.
-/

open FoamCat.RoundCircle (taxi)

namespace FoamCat

/-- A point of the plane lies in the quadrant of some side. -/
theorem exists_side (x : ℝ × ℝ) : ∃ (j : Fin 4) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = taxi x ∧
    x = a • diamondCorner j + b • diamondCorner (j + 1) := by
  rcases le_total 0 x.1 with h1 | h1 <;> rcases le_total 0 x.2 with h2 | h2
  · exact ⟨0, x.1, x.2, h1, h2, by simp [taxi, abs_of_nonneg, h1, h2],
      by simp [diamondCorner]⟩
  · exact ⟨3, -x.2, x.1, by linarith, h1,
      by simp [taxi, abs_of_nonneg, abs_of_nonpos, h1, h2]; ring,
      by simp [diamondCorner]⟩
  · exact ⟨1, x.2, -x.1, h2, by linarith,
      by simp [taxi, abs_of_nonneg, abs_of_nonpos, h1, h2]; ring,
      by simp [diamondCorner]⟩
  · exact ⟨2, -x.1, -x.2, by linarith, by linarith,
      by simp [taxi, abs_of_nonpos, h1, h2],
      by simp [diamondCorner]⟩

end FoamCat
