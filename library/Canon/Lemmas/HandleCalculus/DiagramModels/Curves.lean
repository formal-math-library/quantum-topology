/-
The curves of the stabilising diagram on the standard surface of genus three.
-/
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curves of the stabilising diagram

The standard surface of genus three is the double of the unit disc with three holes.  For a hole
`b` and a real number `t` the double of the vertical chord `x = cᵇ + r t / √(1 + t²)`, from the
upper half of the rim of the hole to the unit circle, is a closed curve that meets the boundary
circle of the hole at one point.

* `HandleCalculus.DiagramModels.chordLoop b t`: this curve.
* `HandleCalculus.DiagramModels.stabilisingCurve c b`: the curve of colour `c` in the block `b`.
-/

open Surface Metric

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The first coordinate of the chord with parameter `t` at the hole `b`. -/
def chordX (b : Fin 3) (t : ℝ) : ℝ :=
  holeCentre 3 b + holeRadius 3 * t / √(1 + t ^ 2)

/-- The second coordinate of the lower end of the chord, on the rim of the hole. -/
def chordLow (t : ℝ) : ℝ := holeRadius 3 / √(1 + t ^ 2)

/-- The second coordinate of the upper end of the chord, on the unit circle. -/
def chordHigh (b : Fin 3) (t : ℝ) : ℝ := √(1 - chordX b t ^ 2)

/-- The profile at a point of the chord divided by the product of its distances to the two
ends. -/
def chordFactor (b : Fin 3) (t y : ℝ) : ℝ :=
  (chordHigh b t + y) * (y + chordLow t) *
    ∏ j ∈ Finset.univ.erase b, ((chordX b t - holeCentre 3 j) ^ 2 + y ^ 2 - holeRadius 3 ^ 2)

/-- The second coordinate of the double of the chord at the angle `u`. -/
def chordY (b : Fin 3) (t : ℝ) (u : Circle) : ℝ :=
  (chordLow t + chordHigh b t) / 2 - (chordHigh b t - chordLow t) / 2 * (u : ℂ).re

/-- The double of the chord with parameter `t` at the hole `b`, as a curve in space. -/
def chordParam (b : Fin 3) (t : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[chordX b t, chordY b t u,
    (u : ℂ).im * ((chordHigh b t - chordLow t) / 2) * √(chordFactor b t (chordY b t u))]

theorem chordLow_pos (t : ℝ) : 0 < chordLow t :=
  div_pos (holeRadius_pos (0 : Fin 3)) (Real.sqrt_pos.2 (by positivity))

theorem sq_chordX_sub (b : Fin 3) (t : ℝ) :
    (chordX b t - holeCentre 3 b) ^ 2 + chordLow t ^ 2 = holeRadius 3 ^ 2 := by
  have h : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [chordX, chordLow, add_sub_cancel_left, div_pow, mul_pow, h]
  field_simp
  ring

theorem chordLow_lt_chordHigh (b : Fin 3) (t : ℝ) :
    chordLow t < chordHigh b t ∧ chordX b t ^ 2 < 1 := by
  have hd := sq_chordX_sub b t
  have h1 := chordLow_pos t
  have hr : holeRadius 3 = 1 / 9 := by norm_num [holeRadius]
  have hc : holeCentre 3 b ^ 2 ≤ 4 / 9 := by fin_cases b <;> norm_num [holeCentre]
  rw [hr] at hd
  have hl : chordLow t ≤ 1 / 9 := abs_le_of_sq_le_sq' (by nlinarith) (by norm_num) |>.2
  have hx : chordX b t ^ 2 < 1 - 1 / 81 := by
    nlinarith [sq_nonneg (chordX b t - 4 * (chordX b t - holeCentre 3 b))]
  exact ⟨Real.lt_sqrt h1.le |>.2 (by nlinarith), by linarith⟩

theorem chordY_mem (b : Fin 3) (t : ℝ) (u : Circle) :
    chordLow t ≤ chordY b t u ∧ chordY b t u ≤ chordHigh b t := by
  have hu : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have h := (chordLow_lt_chordHigh b t).1
  constructor <;> unfold chordY <;> nlinarith

theorem chordFactor_pos (b : Fin 3) (t : ℝ) {y : ℝ} (hy : chordLow t ≤ y) :
    0 < chordFactor b t y := by
  have h1 := chordLow_pos t
  refine mul_pos (mul_pos ?_ (by linarith)) (Finset.prod_pos fun j hj => ?_)
  · have := (chordLow_lt_chordHigh b t).1
    linarith
  · have hd := sq_chordX_sub b t
    have hr : holeRadius 3 = 1 / 9 := by norm_num [holeRadius]
    have hj' : 4 / 9 ≤ (holeCentre 3 b - holeCentre 3 j) ^ 2 := by
      have := Finset.ne_of_mem_erase hj
      fin_cases b <;> fin_cases j <;> first | exact absurd rfl this | norm_num [holeCentre]
    rw [hr] at hd ⊢
    nlinarith [sq_nonneg (chordX b t - holeCentre 3 b + (chordX b t - holeCentre 3 j)),
      sq_nonneg (chordX b t - holeCentre 3 j), sq_nonneg y]

/-- The double of a chord lies on the standard surface. -/
theorem chordParam_mem (b : Fin 3) (t : ℝ) (u : Circle) : chordParam b t u ∈ standard 3 := by
  have hF := (chordFactor_pos b t (chordY_mem b t u).1).le
  have hhi : chordHigh b t ^ 2 = 1 - chordX b t ^ 2 :=
    Real.sq_sqrt (by linarith [(chordLow_lt_chordHigh b t).2])
  have hd := sq_chordX_sub b t
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    linarith
  have e : (1 - chordX b t ^ 2 - chordY b t u ^ 2) *
      ((chordX b t - holeCentre 3 b) ^ 2 + chordY b t u ^ 2 - holeRadius 3 ^ 2) =
      ((u : ℂ).im * ((chordHigh b t - chordLow t) / 2)) ^ 2 *
        ((chordHigh b t + chordY b t u) * (chordY b t u + chordLow t)) := by
    rw [← hhi, ← hd]
    unfold chordY
    linear_combination
      -((chordHigh b t - chordLow t) / 2) ^ 2 *
        ((chordHigh b t + ((chordLow t + chordHigh b t) / 2 -
            (chordHigh b t - chordLow t) / 2 * (u : ℂ).re)) *
          ((chordLow t + chordHigh b t) / 2 - (chordHigh b t - chordLow t) / 2 * (u : ℂ).re +
            chordLow t)) * hu
  rw [mem_standard_iff]
  simp only [chordParam, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b), ← mul_assoc, e, mul_pow,
    Real.sq_sqrt hF, chordFactor]
  ring

theorem continuous_chordParam (b : Fin 3) (t : ℝ) : Continuous (chordParam b t) := by
  unfold chordParam chordY chordFactor
  fun_prop

/-- The double of the chord with parameter `t` at the hole `b`.  It is on the upper sheet where
`u` has positive imaginary part and meets the rim of the hole at `u = 1`. -/
def chordLoop (b : Fin 3) (t : ℝ) : C(Circle, standard 3) :=
  ⟨fun u => ⟨chordParam b t u, chordParam_mem b t u⟩, (continuous_chordParam b t).subtype_mk _⟩

/-- The curve of colour `c` in the block `b` of the stabilising diagram: the boundary circle of
the hole `b` for the colour `b`, the doubles of two parallel chords for `b + 1` and `b + 2`. -/
def stabilisingCurve (c b : Fin 3) : C(Circle, standard 3) :=
  if c = b then holeLoop 3 b else if c = b + 1 then chordLoop b (-1) else chordLoop b 1

end HandleCalculus.DiagramModels
