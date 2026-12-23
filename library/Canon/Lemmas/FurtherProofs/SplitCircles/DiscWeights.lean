/-
Functions on the plane with small integrals over discs in a row.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Plane
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Weights on discs in a row

There are smooth functions, each of them positive in the middle of one of the discs and of its
translates and zero elsewhere, whose sum has small integrals over all discs.

## Main result

* `FurtherProofs.SplitCircles.IsRow.exists_weights`: these functions.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.SplitCircles

theorem disc_subset_disc {c r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') : disc c r ⊆ disc c r' :=
  fun _ hx => lt_of_lt_of_le hx (pow_le_pow_left₀ hr h 2)

/-- The coordinates of the points of a disc. -/
theorem abs_lt_of_mem_disc {c r : ℝ} {x : ℝ × ℝ} (hr : 0 < r) (hx : x ∈ disc c r) :
    |x.1 - c| < r ∧ |x.2| < r :=
  ⟨abs_lt_of_sq_lt_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hx) hr.le,
    abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hx) hr.le⟩

/-- A function which is positive near the point `(c, 0)` and its translates. -/
private def weight (δ c : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (δ - (2 - 2 * Real.cos (x.1 - c)) - x.2 ^ 2)

private theorem contDiff_weight (δ c : ℝ) : ContDiff ℝ ∞ (weight δ c) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem lt_of_weight_ne_zero {δ c : ℝ} {x : ℝ × ℝ} (hx : weight δ c x ≠ 0) :
    2 - 2 * Real.cos (x.1 - c) + x.2 ^ 2 < δ := by
  by_contra h
  exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))

private theorem four_mul_le {y : ℝ} (hy : |y| ≤ Real.pi) (z : ℝ) :
    4 * (y ^ 2 + z ^ 2) ≤ Real.pi ^ 2 * (2 - 2 * Real.cos y + z ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hy) (sq_nonneg Real.pi)
  have h2 : Real.pi ^ 2 * (1 - 2 / Real.pi ^ 2 * y ^ 2) = Real.pi ^ 2 - 2 * y ^ 2 := by
    field_simp
  nlinarith [mul_nonneg (sq_nonneg z)
    (show 0 ≤ Real.pi ^ 2 - 4 by nlinarith [Real.two_le_pi])]

/-- **Weights on discs in a row.** -/
theorem IsRow.exists_weights {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R) :
    ∃ (s : Finset ℝ) (g : ℝ → ℝ × ℝ → ℝ), (∀ c ∈ s, c ∈ K ∧ ContDiff ℝ ∞ (g c) ∧
      (∀ x, 0 ≤ g c x) ∧ (∀ y z, g c (y + 2 * Real.pi, z) = g c (y, z)) ∧
        ∀ x, |x.1 - c| ≤ Real.pi → g c x ≠ 0 → x ∈ disc c (r / 4)) ∧
      tsupport (fun x => ∑ c ∈ s, g c x) ⊆ discs K r ∧
        ∀ c ∈ K, ∫ x in disc c r, ∑ c ∈ s, g c x ∈ Ioo 0 Real.pi := by
  have hr := hK.pos
  have hpi := Real.pi_pos
  have hfin : (K ∩ Icc 0 (2 * Real.pi)).Finite :=
    (isCompact_Icc.inter_left hK.isClosed).finite ⟨.of_forall_le_dist (r := 2 * R)
      (by linarith [hK.lt]) fun c c' h => hK.le c.2.1 c'.2.1 (Subtype.coe_injective.ne h)⟩
  set s := hfin.toFinset
  set δ : ℝ := (r / (2 * Real.pi)) ^ 2 with hδ
  set ε : ℝ := ((s.card + 1) * (4 * r ^ 2))⁻¹
  have hε : 0 < ε := by positivity
  have hδr : Real.pi ^ 2 * δ = 4 * (r / 4) ^ 2 := by
    rw [hδ]
    field_simp
    ring
  have h0 (c : ℝ) (x : ℝ × ℝ) : 0 ≤ ε * weight δ c x :=
    mul_nonneg hε.le (Real.smoothTransition.nonneg _)
  refine ⟨s, fun c x => ε * weight δ c x, fun c hc => ⟨(hfin.mem_toFinset.1 hc).1,
    contDiff_const.mul (contDiff_weight δ c), h0 c, fun y z => ?_, fun x hx h0 => ?_⟩,
      fun x hx => ?_, fun c hc => ?_⟩
  · simp only [weight, add_sub_right_comm, Real.cos_add_two_pi]
  · have h1 := four_mul_le hx x.2
    have h2 := mul_lt_mul_of_pos_left (lt_of_weight_ne_zero (right_ne_zero_of_mul h0))
      (pow_pos hpi 2)
    show (x.1 - c) ^ 2 + x.2 ^ 2 < (r / 4) ^ 2
    linarith
  · -- the support
    have h1 : IsClosed (⋃ c ∈ s, {x : ℝ × ℝ | 2 - 2 * Real.cos (x.1 - c) + x.2 ^ 2 ≤ δ}) :=
      isClosed_biUnion_finset fun c _ => isClosed_le (by fun_prop) continuous_const
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (closure_minimal (fun x hx => by
      obtain ⟨c, hc, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hx)
      exact mem_iUnion₂.2 ⟨c, hc, (lt_of_weight_ne_zero (right_ne_zero_of_mul h0)).le⟩) h1 hx)
    obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.1 (c - Real.pi)
    rw [zsmul_eq_mul] at hl
    have h2 : Function.Periodic (fun y => (y, x.2) ∈ discs K r) (2 * Real.pi) := fun y =>
      propext hK.add_mem_discs_iff
    refine (h2.int_mul l x.1).mp (mem_biUnion (hfin.mem_toFinset.1 hc).1 ?_)
    have h3 := four_mul_le (y := x.1 + l * (2 * Real.pi) - c) (abs_le.2 ⟨by linarith [hl.1],
      by linarith [hl.2]⟩) x.2
    rw [add_sub_right_comm, Real.cos_add_int_mul_two_pi, ← add_sub_right_comm] at h3
    have h4 := mul_le_mul_of_nonneg_left (mem_ofPred.1 hx) (pow_pos hpi 2).le
    show (x.1 + l * (2 * Real.pi) - c) ^ 2 + x.2 ^ 2 < r ^ 2
    nlinarith [pow_pos hr 2]
  · -- the integrals
    have hc0 : Continuous fun x => ∑ c ∈ s, ε * weight δ c x :=
      continuous_finsetSum _ fun c _ => (contDiff_weight δ c).continuous.const_mul ε
    have h1 : disc c r ⊆ Icc (c - r) (c + r) ×ˢ Icc (-r) r := fun x hx => by
      obtain ⟨h1, h2⟩ := abs_lt_of_mem_disc hr hx
      rw [abs_lt] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, ⟨h2.1.le, h2.2.le⟩⟩
    have h2 : IsCompact (Icc (c - r) (c + r) ×ˢ Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
    have h3 : volume (disc c r) < ⊤ := (measure_mono h1).trans_lt h2.measure_lt_top
    constructor
    · refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x =>
        Finset.sum_nonneg fun c' _ => h0 c' x)
          ((hc0.continuousOn.integrableOn_compact h2).mono_set h1)).2 ?_
      refine ((hc0.isOpen_support).inter (isOpen_disc c r)).measure_pos volume ⟨(c, 0), ?_, ?_⟩
      · obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos c 0
        rw [zsmul_eq_mul, zero_add] at hl
        have h4 : Function.Periodic (· ∈ K) (2 * Real.pi) := fun c => propext hK.add_mem_iff
        refine (Finset.sum_pos' (fun c' _ => h0 c' _) ⟨c + l * (2 * Real.pi), hfin.mem_toFinset.2
          ⟨(h4.int_mul l c).mpr hc, Ico_subset_Icc_self hl⟩, mul_pos hε ?_⟩).ne'
        refine Real.smoothTransition.pos_of_pos ?_
        rw [sub_add_cancel_left, Real.cos_neg, Real.cos_int_mul_two_pi]
        norm_num
        positivity
      · show (c - c) ^ 2 + 0 ^ 2 < r ^ 2
        nlinarith [pow_pos hr 2]
    · refine (Real.le_norm_self _).trans_lt
        ((norm_setIntegral_le_of_norm_le_const (C := s.card * ε) h3 fun x _ => ?_).trans_lt ?_)
      · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun c' _ => h0 c' x), ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun c' _ =>
          mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one _)
      · have h4 := measureReal_mono (μ := volume) h1 h2.measure_lt_top.ne
        rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
          Real.volume_real_Icc_of_le (by linarith)] at h4
        have h5 : s.card * ε * (4 * r ^ 2) < 1 := by
          rw [mul_assoc, show ε = _ from mul_inv _ _, inv_mul_cancel_right₀ (by positivity),
            ← div_eq_mul_inv, div_lt_one (by positivity)]
          exact lt_add_one _
        refine (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ s.card * ε)).trans_lt ?_
        nlinarith [Real.two_le_pi]

end FurtherProofs.SplitCircles
