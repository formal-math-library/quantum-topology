/-
A squash of the line into an interval that fixes the unit interval.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A squash that fixes the unit interval

A map of space that is an embedding only near a cube gives one on the whole space when it is
composed with an increasing smooth map of each coordinate into a short interval which is the
identity on `[0, 1]`.

## Main results

* `LatticeConjectures.Removal.exists_unitSquash`: the map of the line.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Removal

/-- An increasing smooth map of the line that is bounded above by `1` and is the identity on the
numbers that are not positive. -/
theorem exists_upperSquash :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y, g y ≤ 1) ∧ ∀ y ≤ 0, g y = y := by
  have hden : ∀ y : ℝ, 1 ≤ 1 + y * expNegInvGlue y := fun y => by
    rcases le_or_gt y 0 with h | h
    · simp [expNegInvGlue.zero_of_nonpos h]
    · nlinarith [expNegInvGlue.nonneg y]
  set g : ℝ → ℝ := fun y => y / (1 + y * expNegInvGlue y) with hg
  have hcd : ContDiff ℝ ∞ g := contDiff_id.div
    (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff)) fun y => (zero_lt_one.trans_le
      (hden y)).ne'
  refine ⟨g, hcd, fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · have he : DifferentiableAt ℝ expNegInvGlue y :=
      (expNegInvGlue.contDiff (n := 1)).differentiable (by simp) y
    rw [hg, ((hasDerivAt_id' y).fun_div
      (((hasDerivAt_id' y).fun_mul he.hasDerivAt).const_add 1)
      (zero_lt_one.trans_le (hden y)).ne').deriv]
    refine div_pos ?_ (pow_pos (zero_lt_one.trans_le (hden y)) 2)
    have key : y ^ 2 * deriv expNegInvGlue y < 1 := by
      rcases le_or_gt y 0 with h | h
      · have hmin : IsLocalMin expNegInvGlue y := Filter.Eventually.of_forall fun t => by
          rw [expNegInvGlue.zero_of_nonpos h]
          exact expNegInvGlue.nonneg t
        rw [hmin.deriv_eq_zero]
        simp
      · have hd : HasDerivAt expNegInvGlue (exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
          refine (((hasDerivAt_inv h.ne').neg.exp).congr_of_eventuallyEq ?_).congr_deriv (by simp)
          filter_upwards [lt_mem_nhds h] with t ht
          simp [expNegInvGlue, not_le.2 ht]
        rw [hd.deriv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 h.ne'), mul_one]
        exact exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 h))
    nlinarith [expNegInvGlue.nonneg y]
  · rw [hg, div_le_one (zero_lt_one.trans_le (hden y))]
    rcases le_or_gt y 0 with h | h
    · simp [expNegInvGlue.zero_of_nonpos h]
      linarith
    · have h1 : 1 - y⁻¹ ≤ expNegInvGlue y := by
        rw [expNegInvGlue, if_neg (not_le.2 h)]
        linarith [add_one_le_exp (-y⁻¹)]
      nlinarith [mul_inv_cancel₀ h.ne']
  · simp [hg, expNegInvGlue.zero_of_nonpos hy]

/-- **The squash.** An increasing smooth map of the line into `[-1, 2]` that is the identity on
`[0, 1]`. -/
theorem exists_unitSquash :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x, f x ∈ Icc (-1 : ℝ) 2) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, f x = x := by
  obtain ⟨g, hg, hpos, hle, hid⟩ := exists_upperSquash
  have hmono : StrictMono g := strictMono_of_deriv_pos hpos
  refine ⟨fun x => -g (-(1 + g (x - 1))), ?_, fun x => ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact (hg.comp (contDiff_const.add (hg.comp (contDiff_id.sub contDiff_const))).neg).neg
  · have hd : ∀ z, HasDerivAt g (deriv g z) z := fun z =>
      (hg.differentiable (by simp) z).hasDerivAt
    rw [show deriv (fun x => -g (-(1 + g (x - 1)))) x = _ from
      ((hd _).comp x (((hd _).comp x ((hasDerivAt_id' x).sub_const 1)).const_add 1).neg).neg.deriv]
    have := mul_pos (hpos (-(1 + g (x - 1)))) (hpos (x - 1))
    simp only [mul_one, mul_neg, neg_neg]
    exact this
  · linarith [hle (-(1 + g (x - 1)))]
  · have h2 : g (-2) ≤ g (-(1 + g (x - 1))) := hmono.monotone (by linarith [hle (x - 1)])
    rw [hid (-2) (by norm_num)] at h2
    linarith
  · change -g (-(1 + g (x - 1))) = x
    rw [hid _ (sub_nonpos.2 hx.2), hid _ (by linarith [hx.1])]
    ring

end LatticeConjectures.Removal
