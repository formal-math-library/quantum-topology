import Canon.Lemmas.ToricCode.Detection
import Canon.Published.ToricCode.ErrorHistory

/-!
# Changes between records of the checks

Modulo two, the sum of two consecutive records is their difference.
-/

namespace Published.Links.DetectionEvents

variable {V : Type*} {T : ℕ}

/-- **The detection events of a history of records agree**: the sums modulo two of consecutive
records, `EdgeTrail.detect`, are `Published.ToricCode.detectionEvents`. -/
theorem detect_eq (r : Fin T → V → ZMod 2) (rf : V → ZMod 2) :
    EdgeTrail.detect r rf = ToricCode.detectionEvents (r, rf) := by
  funext ⟨v, u⟩
  simp only [EdgeTrail.detect, ToricCode.detectionEvents, CharTwo.sub_eq_add]
  congr 1
  · induction u using Fin.lastCases <;> simp
  · induction u using Fin.cases <;> simp

end Published.Links.DetectionEvents
