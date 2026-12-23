/-
Integrals over the unit square.
-/
import Canon.Lemmas.Gauge.CylinderDecay.BoxHomotopy

/-!
# Integrals over the unit square

Let a function on the unit square be bounded at each point by the integrals of two functions over
the two lines through the point.  Then its square is bounded in the mean by their squares.

## Main results

* `FurtherProofs.InstantonKnot.setIntegral_unitSquare`: the integral of a continuous function.
* `FurtherProofs.InstantonKnot.setIntegral_sq_le_unitSquare`: the bound.
-/

open Set MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {u g h : ℝ × ℝ → ℝ}

theorem volume_unitSquare : volume (Icc (0 : ℝ × ℝ) 1) = 1 := by
  rw [Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The integral of a continuous function over the unit square. -/
theorem setIntegral_unitSquare (hu : Continuous u) :
    ∫ z in Icc 0 1, u z = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, u (s, t) := by
  have h1 : IntegrableOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    hu.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h2 : Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := Icc_prod_eq _ _
  rw [h2, Measure.volume_eq_prod, setIntegral_prod _ h1]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **Functions which are bounded by integrals over lines.** -/
theorem setIntegral_sq_le_unitSquare (hu : Continuous u) (hg : Continuous g) (hh : Continuous h)
    (hu0 : ∀ z, 0 ≤ u z) (hle : ∀ x y, u (x, y) ≤
      (∫ s in (0 : ℝ)..1, g (s, y)) + ∫ t in (0 : ℝ)..1, h (x, t)) :
    ∫ z in Icc 0 1, u z ^ 2 ≤ 2 * ∫ z in Icc 0 1, (g z ^ 2 + h z ^ 2) := by
  have h1 {f : ℝ → ℝ} (hf : Continuous f) :
      (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := by
    simpa using Gauge.CylinderDecay.sq_intervalIntegral_le hf zero_lt_one
  have hG : Continuous fun y => ∫ s in (0 : ℝ)..1, g (s, y) ^ 2 := by fun_prop
  have hH : Continuous fun x => ∫ t in (0 : ℝ)..1, h (x, t) ^ 2 := by fun_prop
  have h2 (x y : ℝ) : u (x, y) ^ 2 ≤
      2 * ((∫ s in (0 : ℝ)..1, g (s, y) ^ 2) + ∫ t in (0 : ℝ)..1, h (x, t) ^ 2) := by
    have h3 := h1 (f := fun s => g (s, y)) (by fun_prop)
    have h4 := h1 (f := fun t => h (x, t)) (by fun_prop)
    nlinarith [hle x y, hu0 (x, y),
      sq_nonneg ((∫ s in (0 : ℝ)..1, g (s, y)) - ∫ t in (0 : ℝ)..1, h (x, t))]
  have h5 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g (s, t) ^ 2 =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g (s, t) ^ 2 :=
    intervalIntegral_intervalIntegral_swap (((hg.pow 2).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  calc ∫ z in Icc 0 1, u z ^ 2 = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, u (s, t) ^ 2 :=
        setIntegral_unitSquare (by fun_prop)
    _ ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          2 * ((∫ s in (0 : ℝ)..1, g (s, y) ^ 2) + ∫ t in (0 : ℝ)..1, h (x, t) ^ 2) := by
        refine intervalIntegral.integral_mono zero_le_one (hi (by fun_prop)) (hi (by fun_prop))
          fun x => ?_
        exact intervalIntegral.integral_mono zero_le_one (hi (by fun_prop)) (hi (by fun_prop))
          fun y => h2 x y
    _ = _ := by
        rw [setIntegral_unitSquare (by fun_prop)]
        simp_rw [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_add
          (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_congr fun x _ =>
          intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        rw [intervalIntegral.integral_add (hi continuous_const) (hi hH),
          intervalIntegral.integral_add (hi (by fun_prop)) (hi hH), h5]
        simp

end FurtherProofs.InstantonKnot
