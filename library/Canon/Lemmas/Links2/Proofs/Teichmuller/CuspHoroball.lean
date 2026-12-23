import Canon.Lemmas.Links2.Proofs.Teichmuller.Horocycle
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate

/-!
# Horoballs in the coordinates of a cusp

## Main statements

* `Published2.Links.Teichmuller.cuspHoroball_eq`: the horoball above a height in a coordinate is the
  official horoball of a multiple of the first column of the matrix of the coordinate.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Published2.Links.Teichmuller

open _root_.Teichmuller

/-- **Horoballs at a cusp.** The horoball above the height `Y` in the coordinate `c` is the official
horoball of `√Y` times the first column of `c`. -/
theorem cuspHoroball_eq (c : SL(2, ℝ)) (Y : ℝ) :
    cuspHoroball c Y = Published2.Penner.horoball (√Y • fun i => c i 0) := by
  ext u
  obtain ⟨w, rfl⟩ : ∃ w, c • w = u := ⟨c⁻¹ • u, smul_inv_smul c u⟩
  have hv : (√Y • fun i => c i 0) = ![(mobVec c (√Y, 0)).1, (mobVec c (√Y, 0)).2] := by
    ext i
    fin_cases i <;> simp [mobVec, mul_comm]
  have h : Published2.Penner.conePairing (√Y • fun i => c i 0) (c • w) = √Y ^ 2 / w.im := by
    rw [hv, ← horoHeight_eq, horoHeight_smul]
    simp [horoHeight]
  rw [smul_mem_cuspHoroball, Published2.Penner.horoball, Set.mem_ofPred_eq, h, div_lt_one w.im_pos]
  obtain hY | hY := le_or_gt 0 Y
  · rw [Real.sq_sqrt hY]
  · simp [Real.sqrt_eq_zero_of_nonpos hY.le, hY.trans w.im_pos, w.im_pos]

end Published2.Links.Teichmuller
