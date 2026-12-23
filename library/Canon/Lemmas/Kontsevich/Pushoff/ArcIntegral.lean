/-
Integrals along a knot as sums of integrals over the heights of its edges.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Forms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integrals along a knot

The critical points of the height cut a Morse knot into arcs on which the height is a coordinate.
An integral over the parameter of the knot is therefore a sum over the edges, and the summand of an
edge can be written as an integral over the heights of the edge.

## Main results

* `Picture.PresentsBy.integral_arc`: the substitution of the height on the arc of an edge.
* `Picture.PresentsBy.integral_eq_sum_arcs`: an integral over a period is a sum over the arcs.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The substitution `t = h(x)` in an integral along the arc of an edge, with the height `h`. -/
theorem integral_arc (hP : M.PresentsBy K s) (e : Fin M.c) {G F : ℝ → ℂ}
    (h : ∀ x ∈ Ioo (s e.castSucc) (s e.succ), G x = deriv (K.height 0) x • F (K.height 0 x)) :
    ∫ x in s e.castSucc..s e.succ, G x =
      ((bif M.up e then 1 else -1 : ℤ) : ℂ) * ∫ t in Ioo (M.lo e) (M.hi e), F t := by
  have hd : ∀ x ∈ Ioo (s e.castSucc) (s e.succ),
      HasDerivWithinAt (K.height 0) (deriv (K.height 0) x) (Ioo (s e.castSucc) (s e.succ)) x :=
    fun x _ => (((K.contDiff_height 0).differentiable (by simp)).differentiableAt).hasDerivAt
      |>.hasDerivWithinAt
  rw [intervalIntegral.integral_of_le (hP.strictMono Fin.castSucc_lt_succ).le,
    integral_Ioc_eq_integral_Ioo, ← hP.image_height e,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (hP.injOn_height e)]
  cases he : M.up e
  · rw [cond_false, Int.cast_neg, Int.cast_one, neg_one_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [h x hx, abs_of_neg (hP.deriv_height_neg he hx), neg_smul, neg_neg]
  · rw [cond_true, Int.cast_one, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [h x hx, abs_of_pos (hP.deriv_height_pos he hx)]

/-- An integral over a period is the sum of the integrals over the arcs of the edges. -/
theorem integral_eq_sum_arcs (hP : M.PresentsBy K s) {G : ℝ → ℂ} (hG : Continuous G)
    (hper : Function.Periodic G (2 * Real.pi)) :
    ∫ x in (0 : ℝ)..2 * Real.pi, G x = ∑ e : Fin M.c, ∫ x in s e.castSucc..s e.succ, G x := by
  have h1 := hper.intervalIntegral_add_eq 0 (s 0)
  rw [zero_add, ← hP.last] at h1
  rw [h1]
  set a : ℕ → ℝ := fun k => if h : k < M.c + 1 then s ⟨k, h⟩ else 0 with ha
  have h2 : ∀ e : Fin M.c, ∫ x in s e.castSucc..s e.succ, G x =
      ∫ x in a (e : ℕ)..a ((e : ℕ) + 1), G x := fun e => by
    have h3 : a (e : ℕ) = s e.castSucc := dif_pos (by omega)
    have h4 : a ((e : ℕ) + 1) = s e.succ := dif_pos (by omega)
    rw [h3, h4]
  rw [Finset.sum_congr rfl fun e _ => h2 e,
    Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k + 1), G x) M.c,
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hG.intervalIntegrable _ _]
  have h5 : a 0 = s 0 := dif_pos (by omega)
  have h6 : a M.c = s (Fin.last M.c) := dif_pos (by omega)
  rw [h5, h6]

end Picture.PresentsBy

end Invariance

end Kontsevich

end
