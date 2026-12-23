/-
The levels of the crossings of the wound circles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators

/-!
# The levels of wound crossings

A crossing on a piece is the point of the wound angle at its height, and bounded turns there bound
its level.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.abs_level_le`: the bound.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

open FloerAnalysis FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {j : Fin k}

omit [RiemannSurface X] in
/-- The point of a crossing on a piece is on the wound angle at its height. -/
theorem crossingPoint_wound_eq (hh : F.IsSmallTranslate n h) {q a : Fin d} {P : Piece} {x : ℝ}
    {l : ℤ} (hc : Crossing.wound j P x l ∈ F.crossings A n q a) :
    F.crossingPoint A n h q (.wound j P x l) =
      F.dual j (F.windAngle n h j (F.crossingHeight n h j P x l),
        F.crossingHeight n h j P x l) := by
  obtain ⟨-, -, hx, hxP, hl⟩ := hc
  rw [(hh.crossingHeight_spec hx hxP hl).2, (F.isBand_dual j).periodic_int]
  rfl

omit [RiemannSurface X] in
/-- **Bounded turns bound the level.** -/
theorem abs_level_le (hh : F.IsSmallTranslate n h) {B : ℕ} {P : Piece} {a : Fin d} {x : ℝ}
    {l : ℤ} (hx : x ∈ Ico 0 (2 * π)) (hxP : x ∈ F.pieceLevel P j a) (hl : l ∈ P.levels n)
    (hB : |turns n (F.crossingHeight n h j P x l)| ≤ B) : |l| ≤ B + 2 := by
  obtain ⟨hcH, hw⟩ := hh.crossingHeight_spec hx hxP hl
  set t := F.crossingHeight n h j P x l
  have hr := (hh.radius_mem j t (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self hcH))).1
  rw [windAngle, turnShift] at hw
  have hπ := Real.pi_pos
  have hg := F.gap_lt
  obtain ⟨hB₁, hB₂⟩ := _root_.abs_le.1 hB
  obtain ⟨hr₁, hr₂⟩ := _root_.abs_lt.1 hr
  have h₁ : (l : ℝ) * (2 * π) ≤ ((B : ℝ) + 2) * (2 * π) := by nlinarith [hx.1]
  have h₂ : (-((B : ℝ) + 2)) * (2 * π) ≤ (l : ℝ) * (2 * π) := by nlinarith [hx.2]
  refine _root_.abs_le.2 ⟨?_, ?_⟩
  · exact_mod_cast le_of_mul_le_mul_right h₂ Real.two_pi_pos
  · exact_mod_cast le_of_mul_le_mul_right h₁ Real.two_pi_pos

end FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate

end
