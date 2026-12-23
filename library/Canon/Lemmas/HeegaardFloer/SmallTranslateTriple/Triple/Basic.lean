/-
The sign of a crossing is not zero where the velocities are independent.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The sign of a crossing is not zero where the velocities are independent

## Main results

* `FloerAnalysis.SmallTranslate.crossingSign_ne_zero`: the sign of a crossing is not zero where the
  velocities are independent.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand   bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S} {G : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ}
  {φ η : ℝ}

omit [RiemannSurface S] in
/-- The sign of a crossing is not zero where the velocities are independent. -/
theorem crossingSign_ne_zero {γ γ' : Circle → S} {s t : Circle}
    (h : ((starRingEnd ℂ) (velocity γ s) * velocity γ' t).im ≠ 0) :
    crossingSign γ γ' s t ≠ 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [crossingSign, sign_neg h']; decide
  · rw [crossingSign, sign_pos h']; decide

end FloerAnalysis.SmallTranslate

end
