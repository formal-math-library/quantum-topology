/-
A family of lifted figure-eight curves one of whose members has a cusp.
-/
import Canon.Lemmas.Knot.SingularCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A lifted figure-eight family with a cusp

The lifted figure-eight curves `Knot.lemniscateFamily u`, read at the parameter
`t - (sin u) ^ 2 * sin t`, form a smooth family through the plane figure-eight curve at `u = 0`.
The change of parameter is a bijection of the circle for every `u`, so the double points are
those of the lifted curves; but at `u = π / 2` its derivative vanishes at `t = 0`, so that
member has velocity zero there.
-/

open scoped ContDiff
open Real

noncomputable section

namespace Knot

/-- The change of parameter `t ↦ t - (sin u) ^ 2 * sin t` of the circle. -/
def cuspParam (u t : ℝ) : ℝ := t - Real.sin u ^ 2 * Real.sin t

/-- The lifted figure-eight curve of height `u`, read at the parameter `cuspParam u t`. -/
def cuspedLemniscateFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lemniscateFamily u (cuspParam u t)

/-- At height zero the change of parameter is the identity. -/
theorem cuspParam_zero (t : ℝ) : cuspParam 0 t = t := by simp [cuspParam]

/-- The change of parameter commutes with the shifts by multiples of the period. -/
theorem cuspParam_add_int_mul (u t : ℝ) (m : ℤ) :
    cuspParam u (t + m * (2 * π)) = cuspParam u t + m * (2 * π) := by
  simp only [cuspParam, Real.sin_add_int_mul_two_pi]
  ring

/-- The change of parameter is strictly increasing. -/
theorem strictMono_cuspParam (u : ℝ) : StrictMono (cuspParam u) := by
  intro a b hab
  have h1 : |Real.sin b - Real.sin a| < b - a := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
    have h := Real.abs_sin_lt_abs (x := (b - a) / 2) (by linarith)
    rw [abs_of_pos (show 0 < (b - a) / 2 by linarith)] at h
    have h' : |Real.cos ((b + a) / 2)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [abs_nonneg (Real.sin ((b - a) / 2))]
  have h2 := Real.sin_sq_le_one u
  have h3 := sq_nonneg (Real.sin u)
  have h4 := (abs_lt.1 h1).2
  have h5 : Real.sin u ^ 2 * (Real.sin b - Real.sin a) < b - a := by
    rcases le_total 0 (Real.sin b - Real.sin a) with h | h <;> nlinarith
  unfold cuspParam
  linarith

/-- Two parameters differ by a multiple of the period exactly when their images under the change
of parameter do. -/
theorem cuspParam_sub_eq_int_mul_iff (u s t : ℝ) (m : ℤ) :
    cuspParam u s - cuspParam u t = m * (2 * π) ↔ s - t = m * (2 * π) := by
  constructor
  · intro h
    have h' : cuspParam u s = cuspParam u (t + m * (2 * π)) := by
      rw [cuspParam_add_int_mul]; linarith
    linarith [(strictMono_cuspParam u).injective h']
  · intro h
    rw [show s = t + m * (2 * π) by linarith, cuspParam_add_int_mul]
    ring

/-- The change of parameter fixes the parameters of the double point. -/
theorem cuspParam_lemniscateBranch (u : ℝ) (j : Fin 1) (b : Bool) :
    cuspParam u (lemniscateBranch j b).2 = (lemniscateBranch j b).2 := by
  cases b <;> simp [cuspParam, lemniscateBranch]

/-- The family is jointly smooth. -/
theorem contDiff_cuspedLemniscateFamily_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => cuspedLemniscateFamily p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [cuspedLemniscateFamily, lemniscateFamily, cuspParam] <;> fun_prop

/-- At height zero the family is the plane figure-eight curve. -/
theorem cuspedLemniscateFamily_zero : cuspedLemniscateFamily 0 = lemniscateCurve := by
  funext t
  rw [cuspedLemniscateFamily, cuspParam_zero, lemniscateFamily_zero]

/-- The coincidences of the members of the family are those of the lifted figure-eight curves:
only the double point, and only at height zero. -/
theorem cuspedLemniscateFamily_eq_iff_branch (u : Fin 1 → ℝ) (p q : Fin 1 × ℝ) :
    cuspedLemniscateFamily (u 0) p.2 = cuspedLemniscateFamily (u 0) q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
        ∃ (j : Fin 1) (b : Bool), u j = 0 ∧
          (p.1 = (lemniscateBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (lemniscateBranch j b).2 = m * (2 * π)) ∧
          (q.1 = (lemniscateBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (lemniscateBranch j !b).2 = m * (2 * π)) := by
  refine (lemniscateFamily_eq_iff_branch u (p.1, cuspParam (u 0) p.2)
    (q.1, cuspParam (u 0) q.2)).trans ?_
  have e : ∀ (s : ℝ) (j : Fin 1) (b : Bool) (m : ℤ),
      cuspParam (u 0) s - (lemniscateBranch j b).2 = m * (2 * π) ↔
        s - (lemniscateBranch j b).2 = m * (2 * π) := fun s j b m => by
    have h := cuspParam_sub_eq_int_mul_iff (u 0) s (lemniscateBranch j b).2 m
    rwa [cuspParam_lemniscateBranch] at h
  simp only [cuspParam_sub_eq_int_mul_iff, e]

/-- At the double point the family has the two velocities and the separation of the lifted
figure-eight curves, which are linearly independent. -/
theorem cuspedLemniscateFamily_transversal (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (cuspedLemniscateFamily 0) (lemniscateBranch j true).2,
        deriv (cuspedLemniscateFamily 0) (lemniscateBranch j false).2,
        deriv (fun s : ℝ => cuspedLemniscateFamily s (lemniscateBranch j true).2) 0 -
          deriv (fun s : ℝ => cuspedLemniscateFamily s (lemniscateBranch j false).2) 0] := by
  rw [cuspedLemniscateFamily_zero, ← lemniscateFamily_zero]
  simp only [cuspedLemniscateFamily, cuspParam_lemniscateBranch]
  exact lemniscateFamily_transversal 0 j

/-- The member of height `π / 2` has a cusp: its velocity vanishes at the parameter `0`. -/
theorem deriv_cuspedLemniscateFamily_pi_div_two :
    deriv (cuspedLemniscateFamily (π / 2)) 0 = 0 := by
  have h0 : HasDerivAt (cuspParam (π / 2)) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => t - Real.sin (π / 2) ^ 2 * Real.sin t)
        (1 - Real.sin (π / 2) ^ 2 * Real.cos 0) 0 :=
      (hasDerivAt_id' 0).sub ((Real.hasDerivAt_sin 0).const_mul _)
    rw [Real.sin_pi_div_two, Real.cos_zero] at h
    show HasDerivAt (fun t : ℝ => t - Real.sin (π / 2) ^ 2 * Real.sin t) 0 0
    simpa [Real.sin_pi_div_two] using h
  have h := (hasDerivAt_lemniscateFamily (π / 2) (cuspParam (π / 2) 0)).scomp 0 h0
  rw [zero_smul] at h
  exact h.deriv

end Knot
