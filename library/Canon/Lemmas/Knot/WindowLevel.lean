/-
The points of a curve on a plane `x = c` inside a window in which the curve is the unit circle.
-/
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.PlaneCircleComplement

/-!
# The levels of a curve that is the unit circle in a window

A set `C` of `ℝ³` that agrees with the unit circle of the plane `z = 0` in the window
`|x| < η`, with `η < 1`, meets every plane `x = c` with `|c| < η` in exactly two points: the
points `(c, ±√(1 - c²), 0)`.

## Main results

* `Knot.inter_level_eq_pair_of_window`: the two points, in the coordinates of `Knot.levelPoint`.
-/

open Set

namespace Knot

/-- **The levels in the window.**  A set that is the unit circle of the plane `z = 0` in the
window `|x| < η`, where `η < 1`, meets the plane `x = c`, for `|c| < η`, in the two points
`(c, -√(1 - c²), 0)` and `(c, √(1 - c²), 0)`, and these are different. -/
theorem inter_level_eq_pair_of_window {C : Set (EuclideanSpace ℝ (Fin 3))} {η c : ℝ} (hη : η < 1)
    (hC : C ∩ {p | |p 0| < η} = planeCircle ∩ {p | |p 0| < η}) (hc : |c| < η) :
    C ∩ {p | p 0 = c} =
      {levelPoint c (-(Real.sqrt (1 - c ^ 2) : ℂ)), levelPoint c (Real.sqrt (1 - c ^ 2) : ℂ)} ∧
      levelPoint c (-(Real.sqrt (1 - c ^ 2) : ℂ)) ≠ levelPoint c (Real.sqrt (1 - c ^ 2) : ℂ) := by
  have hpos : 0 < 1 - c ^ 2 := by
    have h1 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 (hc.trans hη)
    linarith
  have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hpos.le
  have hwin : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = c → (p ∈ C ↔ p ∈ planeCircle) := by
    intro p hp
    have hp' : p ∈ {p : EuclideanSpace ℝ (Fin 3) | |p 0| < η} := by
      rw [mem_ofPred_eq, hp]
      exact hc
    have h := Set.ext_iff.1 hC p
    simp only [mem_inter_iff, hp', and_true] at h
    exact h
  refine ⟨?_, fun h => ?_⟩
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hpC, hp0⟩
      obtain ⟨h1, h2⟩ := (hwin p hp0).1 hpC
      have h3 : p 1 ^ 2 = Real.sqrt (1 - c ^ 2) ^ 2 := by
        rw [hsq, ← hp0]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · right
        ext i
        fin_cases i <;> simp [levelPoint, hp0, h4, h2]
      · left
        ext i
        fin_cases i <;> simp [levelPoint, hp0, h4, h2]
    · rintro (rfl | rfl)
      · refine ⟨(hwin _ rfl).2 ⟨?_, ?_⟩, rfl⟩
        · simp only [levelPoint_apply_zero, levelPoint_apply_one, Complex.neg_re,
            Complex.ofReal_re, neg_sq, hsq]
          ring
        · simp
      · refine ⟨(hwin _ rfl).2 ⟨?_, ?_⟩, rfl⟩
        · simp only [levelPoint_apply_zero, levelPoint_apply_one, Complex.ofReal_re, hsq]
          ring
        · simp
  · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simp only [levelPoint_apply_one, Complex.neg_re, Complex.ofReal_re] at h1
    linarith

end Knot
