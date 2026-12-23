/-
The rotation number of the curves of two colours as their total turning.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The rotation number of the curves of two colours as their total turning

The rotation number of the closed polygons formed by the segments with exactly one of two colours,
which is defined by a count of passages, is the sum of the exterior angles over `2π`.

## Main results

* `GlFoam.PlaneWeb.two_pi_mul_bichromeRotation`
-/

open Complex

namespace GlFoam

/-- The angle between two directions with the angles `α` and `β`. -/
theorem toReal_sub_eq {α β : ℝ} (hα : -Real.pi < α) (hα' : α ≤ Real.pi) (hβ : -Real.pi < β)
    (hβ' : β ≤ Real.pi) (h : β - α ≠ Real.pi ∧ β - α ≠ -Real.pi) :
    ((β - α : ℝ) : Real.Angle).toReal = (β + if β < 0 then 2 * Real.pi else 0) -
      (α + if α < 0 then 2 * Real.pi else 0) + 2 * Real.pi *
        if (α < 0 ∨ α = Real.pi) ∧ ¬(β < 0 ∨ β = Real.pi) ∧ 0 < Real.sin (β - α) then 1
        else if ¬(α < 0 ∨ α = Real.pi) ∧ (β < 0 ∨ β = Real.pi) ∧ Real.sin (β - α) < 0 then -1
        else 0 := by
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne h.2 with h1 | h1
  · rw [Real.Angle.toReal_coe_eq_self_add_two_pi_iff.2 ⟨by linarith, h1.le⟩]
    have hs : 0 < Real.sin (β - α) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    split_ifs <;> grind
  rcases lt_or_gt_of_ne h.1 with h2 | h2
  · rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨h1, h2.le⟩]
    rcases lt_trichotomy (β - α) 0 with h3 | h3 | h3
    · have hs : Real.sin (β - α) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h3 h1
      split_ifs <;> grind
    · have hs : β = α := sub_eq_zero.1 h3
      subst hs
      simp
    · have hs : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi h3 h2
      split_ifs <;> grind
  · rw [Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.2 ⟨h2, by linarith⟩]
    have hs : Real.sin (β - α) < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    split_ifs <;> grind

/-- The exterior angle between two directions that are not opposite: the difference of their angles
in `[0, 2π)`, corrected by the passage of the angle `0`. -/
theorem arg_div_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ∀ t : ℝ, 0 < t → w ≠ -(t * z)) :
    (w / z).arg = (w.arg + if w.arg < 0 then 2 * Real.pi else 0) -
      (z.arg + if z.arg < 0 then 2 * Real.pi else 0) +
        2 * Real.pi * passage (z.re, z.im) (w.re, w.im) := by
  have hdown : ∀ x : ℂ, PointsDown (x.re, x.im) ↔ x.arg < 0 ∨ x.arg = Real.pi := fun x => by
    rw [arg_neg_iff, arg_eq_pi_iff, PointsDown, and_comm]
  have hcross : planeCross (z.re, z.im) (w.re, w.im) = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub, planeCross]
    conv_lhs => rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, ← norm_mul_cos_arg w,
      ← norm_mul_sin_arg w]
    ring
  have hpos : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)
  have hangle : (w / z).arg = ((w.arg - z.arg : ℝ) : Real.Angle).toReal := by
    rw [← arg_coe_angle_toReal_eq_arg, arg_div_coe_angle hw hz, Real.Angle.coe_sub]
  have hne : w.arg - z.arg ≠ Real.pi ∧ w.arg - z.arg ≠ -Real.pi := by
    have key : exp (w.arg * I) ≠ -exp (z.arg * I) := fun e => by
      refine h (‖w‖ / ‖z‖) (div_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hz)) ?_
      have h1 : ((‖w‖ / ‖z‖ : ℝ) : ℂ) * z = ‖w‖ * exp (z.arg * I) := by
        rw [ofReal_div, div_mul_eq_mul_div, div_eq_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
          mul_assoc, mul_comm (exp _), norm_mul_exp_arg_mul_I]
      rw [h1, ← mul_neg, ← e, norm_mul_exp_arg_mul_I]
    refine ⟨fun e => key ?_, fun e => key ?_⟩
    · rw [sub_eq_iff_eq_add'.1 e, ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
    · rw [show z.arg = w.arg + Real.pi by linarith, ofReal_add, add_mul, exp_add, exp_pi_mul_I,
        mul_neg_one, neg_neg]
  rw [hangle, toReal_sub_eq (neg_pi_lt_arg z) (arg_le_pi z) (neg_pi_lt_arg w) (arg_le_pi w) hne]
  simp only [passage, hdown, hcross, mul_pos_iff_of_pos_left hpos]
  have hneg : ∀ s, ‖z‖ * ‖w‖ * s < 0 ↔ s < 0 := fun s => by
    rw [← not_le, mul_nonneg_iff_of_pos_left hpos, not_le]
  simp only [hneg]
  push_cast
  rfl

namespace PlaneWeb

variable {N : ℕ} {Γ : PlaneWeb} {c : Fin Γ.numEdges → Finset (Fin N)}

open Classical in
/-- **The rotation number is the total turning.** The rotation number of the curves of two colours,
times `2π`, is the sum of their exterior angles, each between `-π` and `π`: the arguments of the
quotients of the directions of consecutive segments. -/
theorem two_pi_mul_bichromeRotation (h : Γ.IsColouring c) (i j : Fin N) :
    2 * Real.pi * Γ.bichromeRotation c i j = ∑ e, ∑ e',
      if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
          Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
      then (equivRealProd.symm (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e') /
        equivRealProd.symm (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)).arg
      else 0 := by
  set v : Fin Γ.numEdges → ℂ := fun e =>
    equivRealProd.symm (Γ.bichromeTarget c i e - Γ.bichromeSource c i e) with hv
  set P : Fin Γ.numEdges → Fin Γ.numEdges → Prop := fun e e' => e ≠ e' ∧ Γ.IsBichrome c i j e ∧
    Γ.IsBichrome c i j e' ∧ Γ.bichromeTarget c i e = Γ.bichromeSource c i e' with hP
  set F : Fin Γ.numEdges → ℝ := fun e => (v e).arg + if (v e).arg < 0 then 2 * Real.pi else 0
  have hv0 : ∀ e, v e ≠ 0 := fun e h0 => by
    have h1 := congrArg equivRealProd h0
    rw [hv, Equiv.apply_symm_apply] at h1
    rcases bichrome_vector c i e with h2 | h2 <;> rw [h2] at h1
    · exact Γ.tail_ne_head e (sub_eq_zero.1 h1).symm
    · exact Γ.tail_ne_head e (sub_eq_zero.1 h1)
  have hout : ∀ e, (∑ e', if P e e' then F e else 0) = if Γ.IsBichrome c i j e then F e else 0 := by
    intro e
    by_cases he : Γ.IsBichrome c i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_next he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, he, hx.2.1, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.1]
  have hin : ∀ e, (∑ e', if P e' e then F e else 0) = if Γ.IsBichrome c i j e then F e else 0 := by
    intro e
    by_cases he : Γ.IsBichrome c i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_previous he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, hx.2.1, he, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.2.1]
  have hsum : (∑ e, ∑ e', if P e e' then F e' else 0) = ∑ e, ∑ e', if P e e' then F e else 0 := by
    rw [Finset.sum_comm]
    simp only [hin, hout]
  refine (add_eq_left.2 (sub_eq_zero.2 hsum)).symm.trans ?_
  rw [bichromeRotation]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  by_cases hPe : P e e'
  · rw [if_pos hPe, if_pos hPe, if_pos hPe, if_pos hPe,
      arg_div_eq (hv0 e) (hv0 e') fun t ht h1 => ?_]
    · rw [add_comm]
      rfl
    · refine not_opposite hPe.1 hPe.2.2.2 ht (equivRealProd.symm.injective (h1.trans ?_))
      refine Complex.ext ?_ ?_ <;> simp [hv]
  · rw [if_neg hPe, if_neg hPe, if_neg hPe, if_neg hPe]
    simp

end PlaneWeb

end GlFoam
