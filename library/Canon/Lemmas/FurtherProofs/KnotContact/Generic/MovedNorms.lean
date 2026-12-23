/-
Norms of maps of the half plane after a motion of the marked points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierMap
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Norms after a motion

A motion of the half plane near the identity that carries the punctures of a disc to those of
another one changes the scales and the weights by bounded factors.  So a map that is bounded by
another one after the motion has a bounded norm.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_scale_le`: the scales.
* `KnotContact.Gluing.MarkedDisc.exists_eLpNorm_le`: the norms.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open ScaledHalfPlane (area density exists_norm_sub_le scale scale_le scale_pos)

variable {φ : ℂ → ℂ} {k n : ℕ} {E E' : MarkedDisc k n}

/-- The points of the half plane that are no punctures are no marks. -/
theorem MarkedDisc.notMem_marks {z : ℂ} (hz : z ∈ upperHalf) (h : ∀ i, z ≠ E.point i) :
    z ∉ E.marks := fun hm => by
  rcases Finset.mem_insert.1 hm with rfl | hm
  · have : 0 ≤ (-Complex.I).im := hz
    norm_num at this
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
    exact h i hi.symm

section

variable (hφ : ∀ z w, ‖φ z - φ w - (z - w)‖ ≤ 1 / 2 * ‖z - w‖)
include hφ

/-- Motions that are near the identity change distances by bounded factors. -/
theorem norm_map_sub_le (z w : ℂ) :
    ‖φ z - φ w‖ ≤ 2 * ‖z - w‖ ∧ ‖z - w‖ ≤ 2 * ‖φ z - φ w‖ := by
  have h1 := hφ z w
  have h2 := norm_sub_norm_le (φ z - φ w) (z - w)
  have h3 := norm_sub_norm_le (z - w) (φ z - φ w)
  rw [norm_sub_rev (z - w)] at h3
  have := norm_nonneg (z - w)
  constructor <;> linarith

/-- They change the scales and the distance from the origin by bounded factors. -/
theorem MarkedDisc.exists_scale_le (hm : MapsTo φ upperHalf upperHalf)
    (hp : ∀ i, φ (E.point i) = E'.point i) : ∃ K ≥ 1, ∀ z ∈ upperHalf \ E.marks, φ z ∉ E'.marks ∧
      scale E'.marks (φ z) ≤ K * scale E.marks z ∧ scale E.marks z ≤ K * scale E'.marks (φ z) ∧
        1 + ‖φ z‖ ^ 2 ≤ K * (1 + ‖z‖ ^ 2) := by
  set A := 3 + 2 * ‖φ 0‖ with hA
  have hA3 : 3 ≤ A := by linarith [norm_nonneg (φ 0)]
  have hI {z : ℂ} (hz : z ∈ upperHalf) : 1 ≤ ‖z - -Complex.I‖ ∧ ‖z‖ ≤ ‖z - -Complex.I‖ := by
    have hz : 0 ≤ z.im := hz
    rw [sub_neg_eq_add]
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (z + Complex.I))
    rw [Complex.add_im, Complex.I_im] at h1
    refine ⟨by linarith, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have h0 (z : ℂ) : ‖φ z‖ ≤ 2 * ‖z‖ + ‖φ 0‖ ∧ ‖z‖ ≤ 2 * ‖φ z‖ + 2 * ‖φ 0‖ := by
    obtain ⟨h1, h2⟩ := norm_map_sub_le hφ z 0
    rw [sub_zero] at h1 h2
    have h3 := norm_sub_norm_le (φ z) (φ 0)
    have h4 := norm_sub_le (φ z) (φ 0)
    constructor <;> linarith
  have hz' {z : ℂ} (hz : z ∈ upperHalf \ (E.marks : Set ℂ)) : φ z ∉ E'.marks :=
    MarkedDisc.notMem_marks (hm hz.1) fun i hi => hz.2 (by
      have h1 := (norm_map_sub_le hφ z (E.point i)).2
      rw [hi, hp, sub_self, norm_zero, mul_zero] at h1
      rw [sub_eq_zero.1 (norm_le_zero_iff.1 h1)]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hfwd {z : ℂ} (hz : z ∈ upperHalf) : ∀ a ∈ E.marks, ∃ b ∈ E'.marks,
      ‖φ z - b‖ ≤ A * ‖z - a‖ := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      obtain ⟨h1, h2⟩ := hI hz
      have h3 := norm_sub_le (φ z) (-Complex.I)
      rw [norm_neg, Complex.norm_I] at h3
      nlinarith [(h0 z).1, norm_nonneg (φ 0)]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      refine ⟨E'.point i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        ?_⟩
      rw [← hp]
      exact (norm_map_sub_le hφ _ _).1.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hbwd {z : ℂ} (hz : z ∈ upperHalf) : ∀ b ∈ E'.marks, ∃ a ∈ E.marks,
      ‖z - a‖ ≤ A * ‖φ z - b‖ := fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      obtain ⟨h1, h2⟩ := hI (hm hz)
      have h3 := norm_sub_le z (-Complex.I)
      rw [norm_neg, Complex.norm_I] at h3
      nlinarith [(h0 z).2, norm_nonneg (φ 0)]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨E.point i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        ?_⟩
      rw [← hp]
      exact (norm_map_sub_le hφ _ _).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set B := A * √(E.marks.card : ℝ) + A * √(E'.marks.card : ℝ) + (9 + 2 * ‖φ 0‖ ^ 2)
  have hB1 : 0 ≤ A * √(E.marks.card : ℝ) := by positivity
  have hB2 : 0 ≤ A * √(E'.marks.card : ℝ) := by positivity
  refine ⟨B, by nlinarith [sq_nonneg ‖φ 0‖], fun z hz => ⟨hz' hz, ?_, ?_, ?_⟩⟩
  · obtain ⟨a, ha, h1⟩ := exists_norm_sub_le E.isMarking.1 hz.2
    obtain ⟨b, hb, h2⟩ := hfwd hz.1 a ha
    calc scale E'.marks (φ z) ≤ ‖φ z - b‖ := scale_le hb fun h => hz' hz (h ▸ hb)
      _ ≤ A * (√E.marks.card * scale E.marks z) := h2.trans (by gcongr)
      _ = A * √E.marks.card * scale E.marks z := by ring
      _ ≤ B * scale E.marks z := by
        refine mul_le_mul_of_nonneg_right ?_ (scale_pos E.isMarking.1 hz.2).le
        linarith [sq_nonneg ‖φ 0‖]
  · obtain ⟨b, hb, h1⟩ := exists_norm_sub_le E'.isMarking.1 (hz' hz)
    obtain ⟨a, ha, h2⟩ := hbwd hz.1 b hb
    calc scale E.marks z ≤ ‖z - a‖ := scale_le ha fun h => hz.2 (h ▸ ha)
      _ ≤ A * (√E'.marks.card * scale E'.marks (φ z)) := h2.trans (by gcongr)
      _ = A * √E'.marks.card * scale E'.marks (φ z) := by ring
      _ ≤ B * scale E'.marks (φ z) := by
        refine mul_le_mul_of_nonneg_right ?_ (scale_pos E'.isMarking.1 (hz' hz)).le
        linarith [sq_nonneg ‖φ 0‖]
  · have h1 := (h0 z).1
    have h2 : ‖φ z‖ ^ 2 ≤ 8 * ‖z‖ ^ 2 + 2 * ‖φ 0‖ ^ 2 := by
      calc ‖φ z‖ ^ 2 ≤ (2 * ‖z‖ + ‖φ 0‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (2 * ‖z‖ - ‖φ 0‖)]
    have h3 : 9 + 2 * ‖φ 0‖ ^ 2 ≤ B := by linarith
    nlinarith [sq_nonneg ‖φ 0‖, sq_nonneg ‖z‖]

end

/-- They change the weights by bounded factors. -/
theorem endWeight_map_le {X X' : Finset ℂ} {K δ : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) {z : ℂ}
    (hz : 0 < scale X z) (hz' : 0 < scale X' (φ z)) (h : scale X z ≤ K * scale X' (φ z))
    (h' : 1 + ‖φ z‖ ^ 2 ≤ K * (1 + ‖z‖ ^ 2)) :
    endWeight X' δ δ (φ z) ≤ K ^ δ * K ^ δ * endWeight X δ δ z := by
  have h1 := Real.rpow_le_rpow_of_nonpos hz h (neg_nonpos.2 hδ)
  rw [Real.mul_rpow hK.le hz'.le, Real.rpow_neg hK.le, inv_mul_le_iff₀ (by positivity)] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h' hδ
  rw [Real.mul_rpow hK.le (by positivity)] at h2
  rw [endWeight, endWeight, mul_mul_mul_comm]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The norms of maps that are bounded by other ones after a motion. -/
theorem MarkedDisc.exists_eLpNorm_le {φ : ℂ → ℂ}
    (hφ : ∀ z w, ‖φ z - φ w - (z - w)‖ ≤ 1 / 2 * ‖z - w‖) (hb : BijOn φ upperHalf upperHalf)
    (hd : Differentiable ℝ φ) (hp : ∀ i, φ (E.point i) = E'.point i) {δ : ℝ} (hδ : 0 ≤ δ) : ∃ C ≥ 0,
      ∀ {V V' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V'] (f : ℂ → V) (g : ℂ → V')
        (M : ℝ), 0 ≤ M → (∀ᵐ z ∂area E.marks (endWeight E.marks δ δ), ‖f (φ z)‖ ≤ M * ‖g z‖) →
          eLpNorm f 4 (area E'.marks (endWeight E'.marks δ δ)) ≤
            ENNReal.ofReal (C * M) * eLpNorm g 4 (area E.marks (endWeight E.marks δ δ)) := by
  obtain ⟨K, hK, hKs⟩ := MarkedDisc.exists_scale_le hφ hb.mapsTo hp
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ →L[ℝ] ℂ) 2).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  set X := E.marks
  set X' := E'.marks
  have hX := E.isMarking
  have hX' := E'.isMarking
  obtain ⟨_, hw⟩ := isWeight_endWeight hX δ δ
  obtain ⟨_, hw'⟩ := isWeight_endWeight hX' δ δ
  set w := endWeight X δ δ
  set w' := endWeight X' δ δ
  set B := max 1 |D| + K + K ^ δ * K ^ δ
  have hK0 : 0 < K := one_pos.trans_le hK
  have hB0 : 0 ≤ K ^ δ * K ^ δ := by positivity
  have hDB : |D| ≤ B := by linarith [le_max_right 1 |D|]
  have hB1 : 1 ≤ B := by linarith [le_max_left 1 |D|]
  have hKB : K ≤ B := by linarith [le_max_left 1 |D|]
  have hKB' : K ^ δ * K ^ δ ≤ B := by linarith [le_max_left 1 |D|]
  refine ⟨B ^ 2, by positivity, fun {V V'} _ _ f g M hM h => ?_⟩
  have hdet (z : ℂ) : |(fderiv ℝ φ z).det| ≤ B := by
    refine (hD _ (mem_closedBall_zero_iff.2 ?_)).trans ((le_abs_self D).trans hDB)
    exact norm_fderiv_le_of_lip' ℝ zero_le_two (.of_forall fun w => (norm_map_sub_le hφ w z).1)
  have hle : ∫⁻ z, ‖f z‖ₑ ^ (4 : ℝ) ∂area X' w' ≤
      ENNReal.ofReal (B ^ 2 * M) ^ (4 : ℝ) * ∫⁻ z, ‖g z‖ₑ ^ (4 : ℝ) ∂area X w := by
    simp only [area]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw'.aemeasurable
      (.of_forall fun z => ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.aemeasurable
      (.of_forall fun z => ENNReal.ofReal_lt_top)]
    nth_rw 1 [← hb.image_eq]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul _
      ScaledHalfPlane.measurableSet_upperHalf (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
      hb.injOn, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [(ScaledHalfPlane.ae_area_iff hX hw).1 h,
      ScaledHalfPlane.ae_restrict_mem_diff X] with z h1 hz
    obtain ⟨h2, h3, h4, h5⟩ := hKs z hz
    have hs := scale_pos hX.1 hz.2
    have hs' := scale_pos hX'.1 h2
    have h6 : w' (φ z) ≤ B * w z := (endWeight_map_le hδ hK0 hs hs' h4 h5).trans
      (mul_le_mul_of_nonneg_right hKB' (hw.pos z hz).le)
    have h7 : density X' (φ z) ≤ B ^ 2 * density X z := by
      rw [ScaledHalfPlane.density_eq hX'.1 h2, ScaledHalfPlane.density_eq hX.1 hz.2,
        ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← mul_pow]
      exact pow_le_pow_left₀ hs.le (h4.trans (mul_le_mul_of_nonneg_right hKB hs'.le)) 2
    have h8 : 0 ≤ w' (φ z) := (hw'.pos _ ⟨hb.mapsTo hz.1, h2⟩).le
    have h9 : 0 ≤ density X' (φ z) := (ScaledHalfPlane.density_pos hX'.1 h2).le
    have h10 : 0 ≤ w z := (hw.pos z hz).le
    have h11 : 0 ≤ density X z := (ScaledHalfPlane.density_pos hX.1 hz.2).le
    have h12 : B * (B * w z) ^ 4 * (B ^ 2 * density X z) * (M * ‖g z‖) ^ 4 ≤
        (B ^ 2 * M) ^ 4 * (w z ^ 4 * density X z * ‖g z‖ ^ 4) := by
      have h13 : 0 ≤ B ^ 7 * (M ^ 4 * (w z ^ 4 * density X z * ‖g z‖ ^ 4)) := by positivity
      nlinarith
    have h13 (a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal a ^ (4 : ℝ) = ENNReal.ofReal (a ^ 4) := by
      rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
      norm_num
    simp only [Pi.mul_apply]
    rw [← ofReal_norm, ← ofReal_norm, h13 _ (norm_nonneg _), h13 _ (norm_nonneg _),
      h13 _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h12)
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact hdet z
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

end KnotContact.Gluing

end
