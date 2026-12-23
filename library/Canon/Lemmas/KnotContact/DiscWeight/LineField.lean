/-
A fibration of three-space by skew lines whose directions are dual to the fibre sphere over the
round circle.
-/
import Canon.Knot.PairLinkingNumber
import Canon.Knot.Standard
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.KnotContact.Oval

/-!
# The field of a fibration by skew lines

The lines `z ↦ ((a + i b) (1 + i z), z)` fill three-space, one for each point `a + i b` of the
horizontal plane.  Their directions `(-b, a, 1)` form a field that is positive on the round circle,
and a field normal to it pushes the circle off to a curve that links it `-1` times.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Real

/-- The point of the horizontal plane on the line through `q`. -/
def lineBase (q : Space) : Space :=
  !₂[(q 0 + q 1 * q 2) / (1 + q 2 ^ 2), (q 1 - q 0 * q 2) / (1 + q 2 ^ 2), 0]

/-- The direction of the line through `q`. -/
def lineField (q : Space) : Space :=
  !₂[-lineBase q 1, lineBase q 0, 1]

theorem contDiff_lineField : ContDiff ℝ ∞ lineField := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun q : Space => q i := contDiff_euclidean.1 contDiff_id i
  have h1 : ContDiff ℝ ∞ fun q : Space => 1 + q 2 ^ 2 := contDiff_const.add ((h 2).pow 2)
  have h2 (q : Space) : 1 + q 2 ^ 2 ≠ 0 := by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (((h 1).sub ((h 0).mul (h 2))).div h1 h2).neg
  · exact ((h 0).add ((h 1).mul (h 2))).div h1 h2
  · exact contDiff_const

/-- On the round circle the field is the sum of the unit tangent and the vertical vector. -/
theorem lineField_circle (s : ℝ) : lineField (Knot.unknot 0 s) = !₂[-sin s, cos s, 1] := by
  ext i
  fin_cases i <;> simp [lineField, lineBase, show Knot.unknot 0 s = !₂[cos s, sin s, 0] from rfl]

/-- A field normal to the directions of the lines. -/
def lineNormal (q : Space) : Space :=
  !₂[1, 0, -lineField q 0]

theorem contDiff_lineNormal : ContDiff ℝ ∞ lineNormal := by
  have h := contDiff_euclidean.1 contDiff_lineField 0
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact h.neg

theorem inner_lineNormal (q : Space) : ⟪lineNormal q, lineField q⟫ = 0 := by
  rw [lineNormal, lineField, inner_vec]
  simp

/-- It pushes the round circle off to a curve that links it `-1` times. -/
theorem lk_lineNormal {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Knot.lk (Knot.unknot 0) (fun s => Knot.unknot 0 s + ε • lineNormal (Knot.unknot 0 s)) = -1 := by
  have hK (t : ℝ) : Knot.unknot 0 t = !₂[cos t, sin t, 0] := rfl
  -- the curve turns into the second circle of the Hopf link
  set H : ℝ → ℝ → Space := fun u t =>
    !₂[cos t + (ε + u * (1 - ε)), (1 - u) * sin t, (ε + u * (1 - ε)) * sin t] with hH
  have h0 : (fun t => Knot.unknot 0 t + ε • lineNormal (Knot.unknot 0 t)) = H 0 := by
    funext t
    ext i
    fin_cases i <;> simp [hK, hH, lineNormal, lineField, lineBase]
  have h1 : H 1 = Knot.hopfCurve 1 := by
    funext t
    ext i
    fin_cases i <;> simp [hH, Knot.hopfCurve, add_comm]
  have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => Knot.unknot 0) (g₂ := H)
    (u := 0) (u' := 1) (((Knot.unknot.contDiff 0).of_le (by norm_cast)).comp contDiff_snd)
    (by rw [contDiff_euclidean]; intro i; fin_cases i <;> simp [hH] <;> fun_prop)
    (fun _ => Knot.unknot.periodic 0) (fun u t => by simp [hH])
    (fun u hu s t e => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have a := congrArg (fun v : Space => v 0) e
      have b := congrArg (fun v : Space => v 1) e
      have c := congrArg (fun v : Space => v 2) e
      simp only [hK, hH, Matrix.cons_val] at a b c
      have hr : 0 < ε + u * (1 - ε) ∧ ε + u * (1 - ε) ≤ 1 := by
        constructor <;> nlinarith [hu.1, hu.2]
      have ht : sin t = 0 := (mul_eq_zero.1 c.symm).resolve_left hr.1.ne'
      rw [ht, mul_zero] at b
      have hs := sin_sq_add_cos_sq s
      have ht' := sin_sq_add_cos_sq t
      rw [b, a] at hs
      rw [ht] at ht'
      have h2 : (ε + u * (1 - ε)) * (2 * cos t + (ε + u * (1 - ε))) = 0 := by linarith
      nlinarith [(mul_eq_zero.1 h2).resolve_left hr.1.ne'])
  rw [h0, Knot.lk, Knot.integral_det_eq_linkingIntegral]
  refine Knot.Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1) ?_
  rw [key, h1, show (Knot.unknot 0 : ℝ → Space) = Knot.hopfCurve 0 from Knot.hopfCurve_zero.symm,
    Knot.linkingIntegral_hopfCurve (by decide)]
  simp

end KnotContact
