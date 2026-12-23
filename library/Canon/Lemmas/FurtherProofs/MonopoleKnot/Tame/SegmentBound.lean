/-
Bounds in Lebesgue spaces for averages over the segments that end at a point.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Averages over segments in Lebesgue spaces

In three-dimensional space let `A g (x)` be the integral of `g (x - s q)` over the vectors `q` of
length at most `R` and the times `s` of the unit interval.  The kernel of `A` has a singularity of
order two, so `A` is bounded from `L²` to `L⁴` and from `L⁴` to bounded functions.

## Main definitions

* `FurtherProofs.MonopoleKnot.segments R`: the pairs of a vector of length at most `R` and a time.
* `FurtherProofs.MonopoleKnot.segmentSum R g`: the function `A g`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_segmentSum_pow_le`: the bound from `L⁴` to bounded functions.
* `FurtherProofs.MonopoleKnot.exists_lintegral_segmentSum_pow_le`: the bound from `L²` to `L⁴`.
-/

open scoped ENNReal NNReal
open MeasureTheory Set Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The pairs of a vector of length at most `R` and a time of the unit interval. -/
def segments (R : ℝ) : Set (Space × ℝ) := Metric.closedBall 0 R ×ˢ Icc 0 1

theorem isCompact_segments (R : ℝ) : IsCompact (segments R) :=
  (isCompact_closedBall 0 R).prod isCompact_Icc

theorem measurableSet_segments (R : ℝ) : MeasurableSet (segments R) :=
  (isCompact_segments R).measurableSet

/-- The integral of `g` over the segments from `x` to `x - q`, over the vectors `q` of length at
most `R`. -/
def segmentSum (R : ℝ) (g : Space → ℝ≥0∞) (x : Space) : ℝ≥0∞ :=
  ∫⁻ r in segments R, g (x - r.2 • r.1)

/-- A power of the time. -/
def timeWeight (a : ℝ) (r : Space × ℝ) : ℝ≥0∞ := ENNReal.ofReal (r.2 ^ a)

theorem measurable_timeWeight (a : ℝ) : Measurable (timeWeight a) := by
  unfold timeWeight
  fun_prop

variable {R : ℝ} {g : Space → ℝ≥0∞}

theorem measurable_comp_segment (hg : Measurable g) :
    Measurable fun p : Space × Space × ℝ => g (p.1 - p.2.2 • p.2.1) :=
  hg.comp (by fun_prop)

/-- The integral of a function over the translates of a multiple of space. -/
theorem lintegral_comp_sub_smul (hg : Measurable g) (x : Space) {s : ℝ} (hs : 0 < s) :
    ∫⁻ q, g (x - s • q) = ENNReal.ofReal (s ^ (-3 : ℝ)) * ∫⁻ y, g y := by
  have h1 : ∫⁻ q, g (x - s • q) = ∫⁻ z, g (x - z) ∂(Measure.map (s • ·) (volume : Measure Space)) :=
    (lintegral_map (hg.comp (by fun_prop)) (by fun_prop)).symm
  rw [h1, Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
    lintegral_sub_left_eq_self]
  congr 2
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), Real.rpow_neg hs.le]
  norm_cast

/-- The integral of a power over the unit interval is finite. -/
theorem lintegral_rpow_lt_top {a : ℝ} (ha : -1 < a) :
    ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (s ^ a) < ⊤ := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha)
  refine lt_of_le_of_lt (lintegral_mono fun s => ?_) h.2
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The integral of a power of the time over the segments. -/
theorem lintegral_timeWeight_lt_top (R : ℝ) {a : ℝ} (ha : -1 < a) :
    ∫⁻ r in segments R, timeWeight a r < ⊤ := by
  rw [segments, Measure.volume_eq_prod, setLIntegral_prod_symm _
    (measurable_timeWeight a).aemeasurable]
  simp only [timeWeight, lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_lt_top (lintegral_rpow_lt_top ha) measure_closedBall_lt_top

/-- With a high power of the time as weight the integral over the segments is bounded by the
integral over space. -/
theorem exists_lintegral_timeWeight_mul_le (R : ℝ) {a : ℝ} (ha : 2 < a) :
    ∃ C : ℝ≥0, ∀ g : Space → ℝ≥0∞, Measurable g → ∀ x,
      ∫⁻ r in segments R, timeWeight a r * g (x - r.2 • r.1) ≤ C * ∫⁻ y, g y := by
  have hfin := lintegral_rpow_lt_top (a := a + -3) (by linarith)
  refine ⟨(∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (s ^ (a + -3))).toNNReal, fun g hg x => ?_⟩
  have hm : Measurable fun r : Space × ℝ => timeWeight a r * g (x - r.2 • r.1) :=
    (measurable_timeWeight a).mul (hg.comp (by fun_prop))
  rw [ENNReal.coe_toNNReal hfin.ne, segments, Measure.volume_eq_prod,
    setLIntegral_prod_symm _ hm.aemeasurable, ← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_mono_ae' measurableSet_Icc ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  calc ∫⁻ q in Metric.closedBall 0 R, timeWeight a (q, s) * g (x - s • q)
      ≤ ∫⁻ q, timeWeight a (q, s) * g (x - s • q) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (s ^ a) * (ENNReal.ofReal (s ^ (-3 : ℝ)) * ∫⁻ y, g y) := by
        simp only [timeWeight]
        have hm' : Measurable fun q : Space => g (x - s • q) := hg.comp (by fun_prop)
        rw [lintegral_const_mul _ hm', lintegral_comp_sub_smul hg x hs0']
    _ = ENNReal.ofReal (s ^ (a + -3)) * ∫⁻ y, g y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0']

/-- The integral over all ends of the integral over the segments. -/
theorem lintegral_lintegral_timeWeight_mul (R a : ℝ) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ r in segments R, timeWeight a r * g (x - r.2 • r.1) =
      (∫⁻ r in segments R, timeWeight a r) * ∫⁻ y, g y := by
  rw [lintegral_lintegral_swap, ← lintegral_mul_const _ (measurable_timeWeight a)]
  · refine lintegral_congr fun r => ?_
    have hm : Measurable fun x : Space => g (x - r.2 • r.1) := hg.comp (by fun_prop)
    rw [lintegral_const_mul _ hm, lintegral_sub_right_eq_self]
  · exact (((measurable_timeWeight a).comp measurable_snd).mul
      (measurable_comp_segment hg)).aemeasurable

/-- Almost all times are positive. -/
theorem ae_segments_pos (R : ℝ) : ∀ᵐ r ∂(volume.restrict (segments R) : Measure (Space × ℝ)),
    0 < r.2 := by
  have h0 : ∀ᵐ r : Space × ℝ, r.2 ≠ 0 := by
    refine measure_mono_null (t := univ ×ˢ {0}) (fun r hr => ⟨mem_univ _, ?_⟩) ?_
    · simpa using hr
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
  filter_upwards [ae_restrict_mem (measurableSet_segments R), ae_restrict_of_ae h0] with r hr hr0
  exact lt_of_le_of_ne hr.2.1 (Ne.symm hr0)

/-- A power of a weight. -/
theorem timeWeight_rpow {r : Space × ℝ} (hr : 0 < r.2) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    timeWeight a r ^ b = timeWeight (a * b) r := by
  rw [timeWeight, ENNReal.ofReal_rpow_of_nonneg (by positivity) hb, ← Real.rpow_mul hr.le,
    timeWeight]

/-- Weights with exponents of sum zero cancel. -/
theorem timeWeight_mul {r : Space × ℝ} (hr : 0 < r.2) (a b : ℝ) :
    timeWeight a r * timeWeight b r = timeWeight (a + b) r := by
  rw [timeWeight, timeWeight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, timeWeight]

theorem timeWeight_zero (r : Space × ℝ) : timeWeight 0 r = 1 := by
  simp [timeWeight]

/-- The averages are bounded by the norm in `L⁴`. -/
theorem exists_segmentSum_pow_le (R : ℝ) :
    ∃ C : ℝ≥0, ∀ g : Space → ℝ≥0∞, Measurable g → ∀ x,
      segmentSum R g x ^ 4 ≤ C * ∫⁻ y, g y ^ 4 := by
  obtain ⟨C, hC⟩ := exists_lintegral_timeWeight_mul_le R (a := 5 / 2) (by norm_num)
  have hD := lintegral_timeWeight_lt_top R (a := -(5 / 6)) (by norm_num)
  set D := ∫⁻ r in segments R, timeWeight (-(5 / 6)) r with hDdef
  refine ⟨C * D.toNNReal ^ 3, fun g hg x => ?_⟩
  set f₀ : Space × ℝ → ℝ≥0∞ := fun r => timeWeight (5 / 2) r * g (x - r.2 • r.1) ^ 4
  have hf₀ : Measurable f₀ := (measurable_timeWeight _).mul ((hg.comp (by fun_prop)).pow_const 4)
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := volume.restrict (segments R)) Finset.univ
    (f := ![f₀, timeWeight (-(5 / 6))]) (p := ![1 / 4, 3 / 4])
    (fun i _ => by
      fin_cases i <;> [exact hf₀.aemeasurable; exact (measurable_timeWeight _).aemeasurable])
    (by simp; norm_num) (fun i _ => by fin_cases i <;> norm_num)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have heq : segmentSum R g x =
      ∫⁻ r in segments R, f₀ r ^ (1 / 4 : ℝ) * timeWeight (-(5 / 6)) r ^ (3 / 4 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_segments_pos R] with r hr
    have e1 : (g (x - r.2 • r.1) ^ 4) ^ (1 / 4 : ℝ) = g (x - r.2 • r.1) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1, timeWeight_rpow hr _ (by norm_num),
      timeWeight_rpow hr _ (by norm_num), mul_right_comm, timeWeight_mul hr]
    norm_num [timeWeight_zero]
  rw [← heq] at h
  calc segmentSum R g x ^ 4
      ≤ ((∫⁻ r in segments R, f₀ r) ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ)) ^ 4 := by gcongr
    _ = (∫⁻ r in segments R, f₀ r) * D ^ 3 := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (D ^ _),
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ C * (∫⁻ y, g y ^ 4) * D ^ 3 := by
        gcongr
        exact hC (fun y => g y ^ 4) (hg.pow_const 4) x
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hD.ne]
        ring

theorem measurable_segmentSum (hg : Measurable g) : Measurable (segmentSum R g) :=
  (measurable_comp_segment hg).lintegral_prod_right'

/-- The averages are bounded in `L⁴` by the norm in `L²`. -/
theorem exists_lintegral_segmentSum_pow_le (R : ℝ) :
    ∃ C : ℝ≥0, ∀ g : Space → ℝ≥0∞, Measurable g →
      ∫⁻ x, segmentSum R g x ^ 4 ≤ C * (∫⁻ y, g y ^ 2) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_lintegral_timeWeight_mul_le R (a := 9 / 4) (by norm_num)
  have hD := lintegral_timeWeight_lt_top R (a := -(3 / 4)) (by norm_num)
  set D := ∫⁻ r in segments R, timeWeight (-(3 / 4)) r with hDdef
  refine ⟨C * D.toNNReal ^ 3, fun g hg => ?_⟩
  set f : ℝ → Space → Space × ℝ → ℝ≥0∞ := fun a x r => timeWeight a r * g (x - r.2 • r.1) ^ 2
  have hf : ∀ a x, Measurable (f a x) := fun a x =>
    (measurable_timeWeight _).mul ((hg.comp (by fun_prop)).pow_const 2)
  have hpt : ∀ x, segmentSum R g x ^ 4 ≤
      (∫⁻ r in segments R, f (-(3 / 4)) x r) * (C * (∫⁻ y, g y ^ 2)) * D ^ 2 := fun x => by
    have h := ENNReal.lintegral_prod_norm_pow_le (μ := volume.restrict (segments R)) Finset.univ
      (f := ![f (-(3 / 4)) x, f (9 / 4) x, timeWeight (-(3 / 4))]) (p := ![1 / 4, 1 / 4, 1 / 2])
      (fun i _ => by
        fin_cases i <;> [exact (hf _ _).aemeasurable; exact (hf _ _).aemeasurable;
          exact (measurable_timeWeight _).aemeasurable])
      (by simp [Fin.sum_univ_three]; norm_num) (fun i _ => by fin_cases i <;> norm_num)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have heq : segmentSum R g x = ∫⁻ r in segments R, f (-(3 / 4)) x r ^ (1 / 4 : ℝ) *
        f (9 / 4) x r ^ (1 / 4 : ℝ) * timeWeight (-(3 / 4)) r ^ (1 / 2 : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_segments_pos R] with r hr
      have e1 : (g (x - r.2 • r.1) ^ 2) ^ (1 / 4 : ℝ) * (g (x - r.2 • r.1) ^ 2) ^ (1 / 4 : ℝ) =
          g (x - r.2 • r.1) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        timeWeight_rpow hr _ (by norm_num), timeWeight_rpow hr _ (by norm_num),
        timeWeight_rpow hr _ (by norm_num), mul_mul_mul_comm, e1, timeWeight_mul hr,
        mul_right_comm, timeWeight_mul hr]
      norm_num [timeWeight_zero]
    rw [← heq] at h
    calc segmentSum R g x ^ 4
        ≤ ((∫⁻ r in segments R, f (-(3 / 4)) x r) ^ (1 / 4 : ℝ) *
            (∫⁻ r in segments R, f (9 / 4) x r) ^ (1 / 4 : ℝ) * D ^ (1 / 2 : ℝ)) ^ 4 := by gcongr
      _ = (∫⁻ r in segments R, f (-(3 / 4)) x r) * (∫⁻ r in segments R, f (9 / 4) x r) *
            D ^ 2 := by
          rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (D ^ _), ← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := by
          gcongr
          exact hC (fun y => g y ^ 2) (hg.pow_const 2) x
  calc ∫⁻ x, segmentSum R g x ^ 4
      ≤ ∫⁻ x, (∫⁻ r in segments R, f (-(3 / 4)) x r) * (C * (∫⁻ y, g y ^ 2)) * D ^ 2 :=
        lintegral_mono hpt
    _ = D * (∫⁻ y, g y ^ 2) * (C * (∫⁻ y, g y ^ 2)) * D ^ 2 := by
        have hm : Measurable fun x => ∫⁻ r in segments R, f (-(3 / 4)) x r :=
          (((measurable_timeWeight _).comp measurable_snd).mul
            ((measurable_comp_segment hg).pow_const 2)).lintegral_prod_right'
        simp_rw [mul_assoc]
        rw [lintegral_mul_const _ hm,
          lintegral_lintegral_timeWeight_mul (g := fun y => g y ^ 2) R _ (hg.pow_const 2)]
        ring
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hD.ne]
        ring

end FurtherProofs.MonopoleKnot
