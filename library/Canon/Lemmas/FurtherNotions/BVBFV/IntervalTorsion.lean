/-
A torsion half-density of the interval whose values are not real.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity

/-!
# A torsion half-density with values that are not real

On the interval with both ends in the `B`-representation the phase of the torsion half-density has
the argument `-π / 8`.

## Main results

* `FurtherNotions.BVBFV.exists_isTorsionHalfDensity_im_ne_zero`
-/

open Module BVBFV BVBFV.IntervalEdge

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

/-- The phase of the interval with one class, of degree zero, is not real. -/
theorem im_phase_bettiNone_ne_zero : (phase 1 1 bettiNone).im ≠ 0 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have h : ∀ e, phaseExponent 1 bettiNone e = e := fun e => by
    simp [phaseExponent, Finset.sum_range_succ, bettiNone]
  rw [phase, h, h, mul_one, show (-(1 / 4) : ℂ) = ((-(1 / 4) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hπ.le, Complex.im_ofReal_mul]
  refine mul_ne_zero (Real.rpow_pos_of_pos hπ _).ne' ?_
  rw [Complex.ofReal_one, mul_one, Complex.cpow_def_of_ne_zero (neg_ne_zero.2 Complex.I_ne_zero),
    Complex.log_neg_I, Complex.exp_im]
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  have him : (-(Real.pi / 2) * Complex.I * (1 / 4) : ℂ).im = -(Real.pi / 8) := by
    simp
    ring
  rw [him, Real.sin_neg]
  exact neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

/-- **The interval with two `B`-ends has a torsion half-density that is not real.** -/
theorem exists_isTorsionHalfDensity_im_ne_zero :
    ∃ T e, IsTorsionHalfDensity none 1 T ∧ (T e).im ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_isTorsionHalfDensity_of_triangulation (P := none) (ħ := 1) isOfClass_edge
    (exists_simplex_subset ∅)
  have hT' := hT
  obtain ⟨-, -, -, k, hA, hB, e, t, -, -, ht, hval⟩ := hT
  refine ⟨T, e, hT', ?_⟩
  obtain rfl : k = bettiNone := funext fun p => by
    rw [← Fintype.card_fin (k p), ← Fintype.card_fin (bettiNone p), ← finrank_eq_card_basis (hA p),
      ← finrank_eq_card_basis (basesNone (one_ne_zero (α := ℝ)) p)]
  rw [hval, Complex.im_mul_ofReal]
  exact mul_ne_zero im_phase_bettiNone_ne_zero ht.pos.ne'

end FurtherNotions.BVBFV

end
