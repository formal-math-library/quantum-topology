/-
A term of order zero in the coordinate of the end above.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndRates

/-!
# The end above

The coordinate of the last of the four ends is the point of the strip itself, and its time tends to
infinity there.  So a term is read in it as it stands, and its limit is that of the term above.

## Main results

* `FloerTheory.RectangleSigns.rectangleEndTerm_above`: the term at the point with a coordinate.
* `FloerTheory.RectangleSigns.tendsto_rectangleEndTerm_above`: a term constant above has that limit.
-/

open Set Filter
open scoped Topology

namespace FloerTheory.RectangleSigns

variable {d : ℕ} (h : ℝ) (L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- In the coordinate of the end above a term is read at the point with that coordinate. -/
theorem rectangleEndTerm_above (w : ℝ × ℝ) :
    rectangleEndTerm h L B 3 w = B (rectangleEndLine h 3 w) :=
  rfl

/-- A term that is constant for large times has that constant as its limit in the end above. -/
theorem tendsto_rectangleEndTerm_above {B₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {t₀ : ℝ}
    (hB : ∀ w : ℝ × ℝ, t₀ ≤ w.2 → B w = B₀) (n : Filter ℝ) :
    Tendsto (rectangleEndTerm h L B 3) (n ×ˢ rectangleEndFilter 3) (𝓝 B₀) :=
  tendsto_const_nhds.congr' (((eventually_ge_atTop t₀).prod_inr n).mono fun w hw => (hB w hw).symm)

end FloerTheory.RectangleSigns
