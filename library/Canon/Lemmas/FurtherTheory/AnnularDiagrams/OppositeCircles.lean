/-
Two concentric circles that run in opposite directions.
-/
import Canon.Lemmas.Diagram.PlaneNested

/-!
# Two concentric circles that run in opposite directions

The plane diagram `FurtherTheory.AnnularDiagrams.oppositeCircles`: the unit circle, run
counterclockwise, inside the circle of radius `2` about the same centre, run clockwise.  The two
directions tell the circles apart, so that the diagram shows in which order a path from the centre
meets them.
-/

open scoped ContDiff

noncomputable section

namespace FurtherTheory.AnnularDiagrams

open Diagram

/-- The direction of the `i`-th circle: the inner one runs counterclockwise, the outer one
clockwise. -/
def turn (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem turn_eq (i : Fin 2) : turn i = 1 ∨ turn i = -1 := by
  rw [turn]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem turn_mul_self (i : Fin 2) : turn i * turn i = 1 := by
  rcases turn_eq i with h | h <;> rw [h] <;> norm_num

/-- The curves of the diagram. -/
def oppositeCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := nestedCurve i (turn i * t)

theorem hasDerivAt_oppositeCurve (i : Fin 2) (t : ℝ) :
    HasDerivAt (oppositeCurve i) (turn i • deriv (nestedCurve i) (turn i * t)) t := by
  have h : HasDerivAt (nestedCurve i) (deriv (nestedCurve i) (turn i * t)) (turn i * t) :=
    (differentiableAt_of_deriv_ne_zero (deriv_nestedCurve_ne_zero i _)).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => turn i * u) (turn i) t := by
    simpa using (hasDerivAt_id t).const_mul (turn i)
  exact h.scomp t h2

/-- The distance of the circles from the centre. -/
theorem norm_oppositeCurve (i : Fin 2) (t : ℝ) : ‖oppositeCurve i t‖ = (i : ℝ) + 1 :=
  norm_nestedCurve i _

/-- Velocity and position make a negative pair along the inner circle and a positive one along the
outer circle. -/
theorem planeDet_oppositeCurve (i : Fin 2) (t : ℝ) :
    planeDet (deriv (oppositeCurve i) t) (oppositeCurve i t) = -turn i * ((i : ℝ) + 1) ^ 2 := by
  have h : deriv (nestedCurve i) (turn i * t) =
      ((i : ℝ) + 1) • !₂[-Real.sin (turn i * t), Real.cos (turn i * t)] :=
    ((hasDerivAt_roundCurve _).const_smul ((i : ℝ) + 1)).deriv
  rw [(hasDerivAt_oppositeCurve i t).deriv, h, planeDet]
  simp [oppositeCurve, nestedCurve, roundCurve]
  linear_combination (-turn i * ((i : ℝ) + 1) ^ 2) * Real.sin_sq_add_cos_sq (turn i * t)

theorem sameParam_of_oppositeCurve_eq {i j : Fin 2} {s t : ℝ}
    (h : oppositeCurve i s = oppositeCurve j t) : SameParam i j s t := by
  obtain ⟨rfl, k, hk⟩ := sameParam_of_nestedCurve_eq h
  rcases turn_eq i with h1 | h1 <;> rw [h1] at hk
  · exact ⟨rfl, k, by linarith⟩
  · exact ⟨rfl, -k, by push_cast; linarith⟩

/-- Two concentric circles without crossings: the component `0` is the unit circle, run
counterclockwise, and the component `1` the circle of radius `2`, run clockwise. -/
def oppositeCircles : PlaneDiagram 2 where
  toFun := oppositeCurve
  contDiff' i := (Example.nestedPlane.contDiff' i).comp (contDiff_const.mul contDiff_id)
  periodic' i t := by
    have hp := Example.nestedPlane.periodic' i
    show nestedCurve i (turn i * (t + 2 * Real.pi)) = nestedCurve i (turn i * t)
    rcases turn_eq i with h | h <;> rw [h]
    · rw [one_mul, one_mul]
      exact hp t
    · have := hp (-1 * (t + 2 * Real.pi))
      rw [show -1 * (t + 2 * Real.pi) + 2 * Real.pi = -1 * t by ring] at this
      exact this.symm
  deriv_ne_zero' i t := by
    rw [(hasDerivAt_oppositeCurve i t).deriv]
    refine smul_ne_zero (fun h => ?_) (deriv_nestedCurve_ne_zero i _)
    have := turn_mul_self i
    rw [h] at this
    norm_num at this
  transversal' _ _ _ _ h hne := absurd (sameParam_of_oppositeCurve_eq h) hne
  no_triple' _ _ _ _ _ _ h _ := Or.inl (sameParam_of_oppositeCurve_eq h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' _ _ _ _ h hne := absurd (sameParam_of_oppositeCurve_eq h) hne

theorem oppositeCircles_apply (i : Fin 2) (t : ℝ) : oppositeCircles i t = oppositeCurve i t := rfl

/-- The circles do not cross. -/
theorem oppositeCircles_crossings : oppositeCircles.crossings = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (sameParam_of_oppositeCurve_eq (h1.trans h2.symm))

/-- The circles avoid their centre. -/
theorem oppositeCircles_ne_zero (i : Fin 2) (t : ℝ) : oppositeCircles i t ≠ 0 := by
  intro h
  have h1 := norm_oppositeCurve i t
  rw [← oppositeCircles_apply, h, norm_zero] at h1
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  linarith

/-- At the parameter `0` the `i`-th circle is at the point `(i + 1, 0)`. -/
theorem oppositeCircles_zero (i : Fin 2) :
    oppositeCircles i 0 0 = (i : ℝ) + 1 ∧ oppositeCircles i 0 1 = 0 := by
  constructor <;> simp [oppositeCircles_apply, oppositeCurve, nestedCurve, roundCurve]

/-- Each circle meets the positive half of the first axis once, at the parameter `0`. -/
theorem sameParam_of_oppositeCircles_axis {i : Fin 2} {t : ℝ} (h0 : 0 < oppositeCircles i t 0)
    (h1 : oppositeCircles i t 1 = 0) : SameParam i i t 0 := by
  refine sameParam_of_oppositeCurve_eq ?_
  have hn := plane_norm_sq (oppositeCircles i t)
  rw [oppositeCircles_apply, norm_oppositeCurve, ← oppositeCircles_apply, h1] at hn
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 : oppositeCircles i t 0 = (i : ℝ) + 1 := by nlinarith
  obtain ⟨h3, h4⟩ := oppositeCircles_zero i
  rw [← oppositeCircles_apply, ← oppositeCircles_apply]
  ext a
  fin_cases a
  · exact h2.trans h3.symm
  · exact h1.trans h4.symm

end FurtherTheory.AnnularDiagrams

end
