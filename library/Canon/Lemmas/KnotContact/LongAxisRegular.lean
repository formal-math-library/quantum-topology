/-
Regularity of the cylinder over the long axis of the ellipse.
-/
import Canon.KnotContact.DiscOrientation
import Canon.Lemmas.Supplements.KnotContact.CylinderEquation

/-!
# The cylinder over the long axis is regular

For `flowStructure` the boundary values of the three coordinates along the cylinder over the long
axis jump at the origin by the angles `π a` with `0 ≤ a < 1`, and `a = 0` only for the radial one.
So the equation has solutions that tend to a multiple of the radial vector.

## Main statements

* `KnotContact.LongAxisCapping.isRegular_cylinder`.
-/

noncomputable section

namespace KnotContact.LongAxisCapping

open Set
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Complex (I)

/-- The turning over the whole cylinder, between `0` and `1`. -/
def jump (i : Fin 3) : ℝ := turn i + (i : ℕ)

theorem jump_mem (i : Fin 3) : 0 ≤ jump i ∧ jump i < 1 ∧ (jump i = 0 → i = 0) := by
  have := turnFirst_mem
  have := turnSecond_mem
  fin_cases i <;> simp [jump, turn] <;>
    (try refine ⟨?_, ?_, fun h => ?_⟩) <;> linarith

variable {D : ConeDisc ellipse flowStructure}

/-- On either boundary ray the boundary condition is that of the end of the chord there. -/
theorem boundaryFrame_cylinder (hmap : D.toFun = stripMap longAxis 0) {s : ℝ} (hs : s ≠ 0) :
    D.boundaryFrame s = frame (if 0 < s then 2 else -2) := by
  rw [ConeDisc.boundaryFrame, hmap]
  have e : stripMap longAxis 0 s = ((stripMap longAxis 0 s).1,
      Real.exp (longAxis.length / Real.pi * (halfLog s).re) • longAxis.start.2) := by
    simp [stripMap, stripLine]
  rw [e]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [if_neg (not_lt.2 h.le), frame_eq_finish le_rfl, stripMap_fst_neg longAxis 0 h]
    exact coneCondition_scale (FurtherNotions.ConormalCone.finish_mem longAxis)
      (Real.exp_pos _)
  · rw [if_pos h, frame_eq_start le_rfl, stripMap_fst_pos longAxis 0 h]
    exact coneCondition_scale (FurtherNotions.ConormalCone.start_mem longAxis)
      (Real.exp_pos _)

/-- The values of `line i z ^ jump i` on the boundary are on the lines of the boundary
condition. -/
theorem line_jump (i : Fin 3) {s : ℝ} (hs : s ≠ 0) :
    ∃ r : ℝ, line i * Complex.exp (jump i * halfLog s) =
      r * (line i * lineDir (turn i) (if 0 < s then 2 else -2)) := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine ⟨Real.exp (jump i * Real.log (-s)) * (-1) ^ (i : ℕ), ?_⟩
    have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
      simp
    rw [if_neg (not_lt.2 h.le), lineDir, cutLog_im_neg le_rfl, e,
      halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
    push_cast
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    simp only [jump]
    push_cast
    rw [show ∀ p q r : ℂ, p * q * (line i * r) = line i * (p * q * r) from fun _ _ _ => by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  · refine ⟨Real.exp (jump i * Real.log s), ?_⟩
    have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
      rw [← Complex.ofReal_exp, Real.exp_log h]
    rw [if_pos h, lineDir_pos i le_rfl, e, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
    push_cast
    ring

theorem isRegular_cylinder (i₀ : Fin D.arity) (hx : ∀ i, D.puncture i = 0)
    (hpos : D.positive = longAxis) (hmap : D.toFun = stripMap longAxis 0) : D.IsRegular := by
  have hF : ∀ s : ℝ, s ≠ 0 → ∀ t : Fin 3 → ℝ,
      (fun i => (t i : ℂ) * (line i * Complex.exp (jump i * halfLog s))) ∈
        range (D.boundaryFrame s) := fun s hs t => by
    choose r hr using fun i => line_jump i hs
    refine ⟨![t 1 * r 1, t 2 * r 2, t 0 * r 0], funext fun i => ?_⟩
    rw [boundaryFrame_cylinder hmap hs, frame_apply, hr i]
    fin_cases i <;> simp [index, mul_assoc]
  intro f hf
  obtain ⟨ρ, hρ, ξ, ⟨h0, hs, hb, hn, a, hp⟩, h⟩ := Supplements.CylinderEquation.exists_solution
    longAxis i₀ hx (fun i => ⟨(jump_mem i).1, (jump_mem i).2.1⟩) line_ne_zero hF hf
  refine ⟨ξ, ⟨h0, hs, hb, hn, a * ρ 0, ?_⟩, 0, ?_⟩
  · have e : (fun i => ρ i * line i : Vec) = ρ 0 • radialVector flowStructure D.positive := by
      rw [hpos, radialVector_longAxis]
      funext i
      fin_cases i
      · simp [line]
      · simp [hρ 1 fun h => by simpa using (jump_mem 1).2.2 h]
      · simp [hρ 2 fun h => by simpa using (jump_mem 2).2.2 h]
    rwa [e, smul_smul] at hp
  · simpa [ConeDisc.potential, hmap] using h

end KnotContact.LongAxisCapping

end
