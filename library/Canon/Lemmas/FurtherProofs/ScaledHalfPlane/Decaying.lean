/-
Maps of the half plane with marked points that are small at the ends.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Estimate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Small maps

A map that is smaller, for the weight, than a power of the scale near the marked points and than a
power of its inverse near infinity is in `L⁴`.

## Main results

* `ScaledHalfPlane.memLp_area_of_norm_le`
* `ScaledHalfPlane.exists_norm_le_min_scale`: bounds near the marked points and near infinity.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {X : Finset ℂ} {w : ℂ → ℝ} {C M : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A power with the exponent near `-1 / 2` from above near the origin, and from below near
infinity, is in `L⁴` of the plane. -/
theorem memLp_min_norm {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z : ℂ => min ‖z‖ ‖z‖⁻¹ ^ ε * (√‖z‖)⁻¹) 4 volume := by
  have hm : Measurable fun z : ℂ => min ‖z‖ ‖z‖⁻¹ ^ ε * (√‖z‖)⁻¹ := by fun_prop
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp) (by simp)]
  have h1 : (fun z : ℂ => ‖min ‖z‖ ‖z‖⁻¹ ^ ε * (√‖z‖)⁻¹‖ ^ (4 : ℝ≥0∞).toReal) =
      fun z : ℂ => (fun y : ℝ => min y y⁻¹ ^ (4 * ε) * (y ^ 2)⁻¹) ‖z‖ := by
    funext z
    have h2 : 0 ≤ min ‖z‖ ‖z‖⁻¹ := le_min (norm_nonneg z) (inv_nonneg.2 (norm_nonneg z))
    rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul h2, mul_comm ε]
    congr 1
    rw [Real.inv_rpow (by positivity), show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, pow_mul, Real.sq_sqrt (norm_nonneg z)]
  rw [h1, integrable_fun_norm_addHaar (μ := volume) (E := ℂ)
    (f := fun y : ℝ => min y y⁻¹ ^ (4 * ε) * (y ^ 2)⁻¹), ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    Complex.finrank_real_complex]
  refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (r := 4 * ε - 1) (by linarith))).congr_fun
        (fun y hy => ?_) measurableSet_Ioc
    have h2 : min y y⁻¹ = y := min_eq_left (hy.2.trans ((one_le_inv₀ hy.1).2 hy.2))
    simp only [h2, Real.rpow_sub_one hy.1.ne', smul_eq_mul, Nat.reduceSub, pow_one]
    field_simp
  · refine (integrableOn_Ioi_rpow_of_lt (a := -(4 * ε) - 1) (by linarith) one_pos).congr_fun
      (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := one_pos.trans hy
    have h2 : min y y⁻¹ = y⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hy.le).trans hy.le)
    simp only [h2, Real.rpow_sub_one hy0.ne', smul_eq_mul, Real.inv_rpow hy0.le,
      Real.rpow_neg hy0.le, Nat.reduceSub, pow_one]
    field_simp

/-- **Small maps.** -/
theorem memLp_area_of_norm_le (hX : IsMarking X) (hw : IsWeight X M w) {g : ℂ → E}
    (hg : ContinuousOn g (upperHalf \ X)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z ∈ upperHalf \ X, w z * ‖g z‖ ≤ C * min (scale X z) (scale X z)⁻¹ ^ ε) :
    MemLp g 4 (area X w) := by
  refine ⟨(aestronglyMeasurable_of_continuousOn hg).mono_ac (area_absolutelyContinuous X w), ?_⟩
  rw [eLpNorm_area hX hw]
  have hs := fun z (hz : z ∈ upperHalf \ (X : Set ℂ)) => scale_pos hX.1 (z := z) hz.2
  set H : ℂ → ℝ := fun z => min ‖z‖ ‖z‖⁻¹ ^ ε * (√‖z‖)⁻¹
  set N : ℝ := √X.card
  have hN : 1 ≤ N := Real.one_le_sqrt.2 (by exact_mod_cast hX.1.card_pos)
  have hH : MemLp (fun z => |C| * N ^ ε * √N * ∑ a ∈ X, H (z - a)) 4 (volume.restrict upperHalf) :=
    ((memLp_finsetSum X fun a _ => (memLp_min_norm hε).comp_measurePreserving
      (measurePreserving_sub_right volume a)).const_mul _).restrict _
  refine (hH.mono' ?_ ?_).2
  · refine aestronglyMeasurable_of_continuousOn (X := X) (ContinuousOn.smul
      (hw.contDiffOn.continuousOn.mul ((continuousOn_scale hX).sqrt.inv₀ fun z hz =>
        (Real.sqrt_pos.2 (hs z hz)).ne')) hg)
  · filter_upwards [ae_restrict_mem_diff X] with z hz
    have hsz := hs z hz
    obtain ⟨a, ha, hza⟩ := exists_norm_sub_le hX.1 (z := z) hz.2
    have hza' : scale X z ≤ ‖z - a‖ := scale_le ha fun h => hz.2 (h ▸ ha)
    have h0 : 0 < ‖z - a‖ := hsz.trans_le hza'
    have h1 : min (scale X z) (scale X z)⁻¹ ≤ N * min ‖z - a‖ ‖z - a‖⁻¹ := by
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hN)]
      refine le_min ((min_le_left _ _).trans (hza'.trans (le_mul_of_one_le_left h0.le hN)))
        ((min_le_right _ _).trans ?_)
      rw [← div_eq_mul_inv, le_div_iff₀ h0, inv_mul_le_iff₀ hsz, mul_comm]
      exact hza
    have h2 : (√(scale X z))⁻¹ ≤ √N * (√‖z - a‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h0), inv_mul_le_iff₀ (Real.sqrt_pos.2 hsz),
        ← Real.sqrt_mul hsz.le, mul_comm (scale X z)]
      exact Real.sqrt_le_sqrt hza
    have h3 : 0 ≤ min (scale X z) (scale X z)⁻¹ := le_min hsz.le (inv_nonneg.2 hsz.le)
    have h4 : 0 ≤ min ‖z - a‖ ‖z - a‖⁻¹ := le_min h0.le (inv_nonneg.2 h0.le)
    calc ‖(w z * (√(scale X z))⁻¹) • g z‖ = w z * ‖g z‖ * (√(scale X z))⁻¹ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw.pos z hz).le (by positivity))]
          ring
      _ ≤ |C| * (N * min ‖z - a‖ ‖z - a‖⁻¹) ^ ε * (√N * (√‖z - a‖)⁻¹) := by
          refine mul_le_mul ((h z hz).trans ?_) h2 (by positivity) (by positivity)
          exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow h3 h1 hε.le) (by positivity)
            (abs_nonneg C)
      _ = |C| * N ^ ε * √N * H (z - a) := by
          rw [Real.mul_rpow (by positivity) h4]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => H (z - a))
            (fun b _ => ?_) ha) (by positivity)
          exact mul_nonneg (Real.rpow_nonneg (le_min (norm_nonneg _) (by positivity)) _)
            (by positivity)

omit [NormedSpace ℝ E] in
/-- A map that is at most a power of the distance near the marked points and of its inverse near
infinity is bounded by such powers of the scale. -/
theorem exists_norm_le_min_scale (hX : IsMarking X) {g : ℂ → E}
    (hg : ContinuousOn g (upperHalf \ X))
    (h : ∀ a ∈ X, ∃ κ > (0 : ℝ), ∃ C : ℝ, ∃ r > 0, ∀ z ∈ upperHalf \ (X : Set ℂ), ‖z - a‖ ≤ r →
      ‖g z‖ ≤ C * ‖z - a‖ ^ κ)
    (h' : ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ z ∈ upperHalf \ (X : Set ℂ), R ≤ ‖z‖ →
      ‖g z‖ ≤ C * ‖z‖⁻¹ ^ κ) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ upperHalf \ (X : Set ℂ),
      ‖g z‖ ≤ C * min (scale X z) (scale X z)⁻¹ ^ η := by
  choose! κ hκ C r hr h using h
  obtain ⟨κ', hκ', C', R, h'⟩ := h'
  obtain ⟨b, hb⟩ := hX.1
  have hs := fun z (hz : z ∈ upperHalf \ (X : Set ℂ)) => scale_pos hX.1 (z := z) hz.2
  set N : ℝ := √X.card
  have hN : 1 ≤ N := Real.one_le_sqrt.2 (by exact_mod_cast hX.1.card_pos)
  obtain ⟨a₁, ha₁, hκ₁⟩ := X.exists_min_image κ hX.1
  obtain ⟨a₂, ha₂, hr₂⟩ := X.exists_min_image r hX.1
  set η := min (κ a₁) κ'
  have hη : 0 < η := lt_min (hκ a₁ ha₁) hκ'
  set s₀ := min (r a₂) 1 / N
  have hs₀ : 0 < s₀ := div_pos (lt_min (hr a₂ ha₂) one_pos) (by positivity)
  set S := max (max (2 * ‖b‖) (2 * R)) 2
  -- in between
  obtain ⟨D, hD⟩ := (isCompact_scale hX hs₀ S).exists_bound_of_continuousOn
    (hg.mono fun z hz => hz.1)
  have hS : 0 < S := two_pos.trans_le (le_max_right _ _)
  set m := min s₀ S⁻¹
  have hm : 0 < m := lt_min hs₀ (inv_pos.2 hS)
  refine ⟨η, hη, max (max (∑ a ∈ X, |C a| * N ^ κ a) (|C'| * 2 ^ κ')) (|D| / m ^ η),
    fun z hz => ?_⟩
  have hsz := hs z hz
  have hmin : 0 ≤ min (scale X z) (scale X z)⁻¹ := le_min hsz.le (inv_nonneg.2 hsz.le)
  rcases lt_or_ge (scale X z) s₀ with h1 | h1
  · obtain ⟨a, ha, hza⟩ := exists_norm_sub_le hX.1 (z := z) hz.2
    have h2 : N * scale X z ≤ min (r a₂) 1 := by
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact h1.le
    have h3 : scale X z ≤ 1 := (le_mul_of_one_le_left hsz.le hN).trans (h2.trans (min_le_right _ _))
    have h4 : min (scale X z) (scale X z)⁻¹ = scale X z :=
      min_eq_left (h3.trans ((one_le_inv₀ hsz).2 h3))
    calc ‖g z‖ ≤ C a * ‖z - a‖ ^ κ a :=
          h a ha z hz (hza.trans (h2.trans ((min_le_left _ _).trans (hr₂ a ha))))
      _ ≤ |C a| * (N * scale X z) ^ κ a := mul_le_mul (le_abs_self _)
          (Real.rpow_le_rpow (norm_nonneg _) hza (hκ a ha).le) (by positivity) (abs_nonneg _)
      _ ≤ |C a| * N ^ κ a * scale X z ^ η := by
          rw [Real.mul_rpow (by positivity) hsz.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hsz h3
            ((min_le_left _ _).trans (hκ₁ a ha))) (by positivity)
      _ ≤ _ := by
          rw [h4]
          refine mul_le_mul_of_nonneg_right ((Finset.single_le_sum
            (f := fun a => |C a| * N ^ κ a) (fun _ _ => by positivity) ha).trans
              ((le_max_left _ _).trans (le_max_left _ _))) (by positivity)
  · rcases lt_or_ge S (scale X z) with h2 | h2
    · have h3 : scale X z ≤ ‖z‖ + ‖b‖ :=
        (scale_le hb (by rintro rfl; exact hz.2 hb)).trans (norm_sub_le z b)
      have h4 : scale X z ≤ 2 * ‖z‖ := by
        linarith [(le_max_left _ _).trans ((le_max_left _ _).trans h2.le)]
      have h5 : R ≤ ‖z‖ := by
        linarith [(le_max_right _ _).trans ((le_max_left _ _).trans h2.le)]
      have h6 : 1 ≤ scale X z := by linarith [(le_max_right _ _).trans h2.le]
      have h7 : min (scale X z) (scale X z)⁻¹ = (scale X z)⁻¹ :=
        min_eq_right ((inv_le_one_of_one_le₀ h6).trans h6)
      have h8 : ‖z‖⁻¹ ≤ 2 * (scale X z)⁻¹ := by
        have h9 : 0 < ‖z‖ := by linarith
        rw [← div_eq_mul_inv, le_div_iff₀ hsz, inv_mul_le_iff₀ h9, mul_comm]
        exact h4
      calc ‖g z‖ ≤ C' * ‖z‖⁻¹ ^ κ' := h' z hz h5
        _ ≤ |C'| * (2 * (scale X z)⁻¹) ^ κ' := mul_le_mul (le_abs_self _)
            (Real.rpow_le_rpow (by positivity) h8 hκ'.le) (by positivity) (abs_nonneg _)
        _ ≤ |C'| * 2 ^ κ' * (scale X z)⁻¹ ^ η := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
              (inv_le_one_of_one_le₀ h6) (min_le_right _ _)) (by positivity)
        _ ≤ _ := by
            rw [h7]
            exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (by positivity)
    · have h3 : m ≤ min (scale X z) (scale X z)⁻¹ := min_le_min h1 (inv_anti₀ hsz h2)
      calc ‖g z‖ ≤ |D| := (hD z ⟨hz, h1, h2⟩).trans (le_abs_self D)
        _ = |D| / m ^ η * m ^ η := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hm.le h3 hη.le) (by positivity)
            (by positivity)

end ScaledHalfPlane

end
