/-
The circles of an unknot with a unit framing as the circles of a handle.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Slope
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Handle

/-!
# Unit framings and handles

The circles of `FloerAnalysis.FramedUnknot` with the framing `1` or `-1` meet each other once and
avoid the disc of radius one about the basepoint, so that they can be sewn to a triple as the
circles of a handle.

## Main results

* `FloerAnalysis.FramedUnknot.isHandleTriple`: they are the circles of a handle.
-/

open scoped Real
open Set HeegaardFloer FloerAnalysis.Stab FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerAnalysis.FramedUnknot

open TorusCircles

/-- A framing that is a unit avoids the disc about the basepoint. -/
theorem curveC_notMem_source {m : ℤ} (hm : IsUnit m) (t : Circle) :
    curveC m 0 t ∉ (torusCoordinates.coord 0).source := fun ht => by
  have hn := ((mem_scaledChart_source _ 0 _ _).1 ht).2
  rw [sub_zero, show curveC m 0 t = AngleTorus.mk t (Circle.exp (π / 2) * t ^ m) from rfl,
    torusCenter, AngleTorus.chartAt_mk_apply, norm_mul, Complex.norm_add_mul_I,
    show ‖(4 : ℂ)‖ = 4 by norm_num] at hn
  set x := ((t / Circle.exp π : Circle) : ℂ).arg with hx
  set y := ((Circle.exp (π / 2) * t ^ m / Circle.exp π : Circle) : ℂ).arg with hy
  have h1 : x ^ 2 + y ^ 2 < 1 := by
    have : √(x ^ 2 + y ^ 2) < 1 := by linarith
    rwa [Real.sqrt_lt' one_pos, one_pow] at this
  have ht : t = Circle.exp (π + x) := by
    rw [Circle.exp_add, hx, Circle.exp_arg, mul_div_cancel]
  have hyx : Circle.exp y = Circle.exp (π / 2 + m * (π + x) - π) := by
    rw [hy, Circle.exp_arg, Circle.exp_sub, ← framing_exp, ← ht]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hyx
  have hpi := Real.pi_gt_three
  have h2 : 2 * (y - m * x) = π * (2 * (m + 2 * k) - 1 : ℤ) := by
    push_cast
    linarith
  have h3 : (1 : ℝ) ≤ ((2 * (m + 2 * k) - 1 : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (2 * (m + 2 * k) - 1) ^ 2 := by
      have : (2 * (m + 2 * k) - 1 : ℤ) ≠ 0 := by omega
      have := sq_pos_of_ne_zero this
      omega
    exact_mod_cast this
  have h4 : (9 : ℝ) ≤ (2 * (y - m * x)) ^ 2 := by
    rw [h2, mul_pow]
    nlinarith
  rcases Int.isUnit_iff.1 hm with rfl | rfl
  · push_cast at h4
    nlinarith [sq_nonneg (y + x)]
  · push_cast at h4
    nlinarith [sq_nonneg (y - x)]

/-- **The circles of an unknot with a unit framing are the circles of a handle.** -/
theorem isHandleTriple {m : ℤ} (hm : IsUnit m) :
    IsHandleTriple ![curveA 0, curveB 0, curveC m 0] := by
  have hfam : ∀ i, ∃ g : Fin 1 → Circle → AngleTorus, ![curveA 0, curveB 0, curveC m 0] i = g 0 ∧
      IsAttachingFamily g point := fun i => by
    fin_cases i
    exacts [⟨_, rfl, attaching_curveA⟩, ⟨_, rfl, attaching_curveB⟩, ⟨_, rfl, attaching_curveC m⟩]
  have hv : ∀ i s, velocity (![curveA 0, curveB 0, curveC m 0] i) s =
      ![1, Complex.I, 1 + m * Complex.I] i := fun i s => by
    fin_cases i
    exacts [velocity_meridianCurve 1 0 s, velocity_longitudeCurve 1 0 s, velocity_curveC m 0 s]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne_zero
  have hAB : range (curveA 0) ∩ range (curveB 0) = {AngleTorus.mk 1 1} := by
    ext q
    rw [mem_inter_iff, curveA, curveB, mem_range_meridianCurve, mem_range_longitudeCurve]
    exact ⟨fun h => Prod.ext h.2 h.1, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  refine ⟨fun i => ?_, fun i => ?_, fun i s => ?_, fun i t => ?_, fun i => ?_, fun i j hij => ?_,
    fun i j hij s t _ => ?_, ?_⟩
  · obtain ⟨g, e, hg⟩ := hfam i
    rw [e]
    exact (hg.1 0).contMDiff.comp contMDiff_circleExp
  · obtain ⟨g, e, hg⟩ := hfam i
    exact e ▸ (hg.1 0).isEmbedding.injective
  · rw [hv]
    fin_cases i <;> simp [Complex.ext_iff]
  · fin_cases i
    exacts [(mk_notMem_torusCoord_source t).1, (mk_notMem_torusCoord_source t).2,
      curveC_notMem_source hm t]
  · obtain ⟨g, e, hg⟩ := hfam i
    rw [e, ← circleSet_fin_one]
    exact hg.2.2.1
  · have key : ∀ i j : Fin 3, i < j → ∃ p, range (![curveA 0, curveB 0, curveC m 0] i) ∩
        range (![curveA 0, curveB 0, curveC m 0] j) = {p} := fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact ⟨_, hAB⟩
        | exact ⟨_, inter_curveA_curveC hm⟩
        | exact ⟨_, inter_curveB_curveC m⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [inter_comm]
      exact key j i h
  · rw [hv, hv]
    fin_cases i <;> fin_cases j <;> simp_all
  · have h := (isPointedTriple m).2.2.2.2.2.2.2
    simp only [circleSet_fin_one] at h
    exact h

end FloerAnalysis.FramedUnknot

end
