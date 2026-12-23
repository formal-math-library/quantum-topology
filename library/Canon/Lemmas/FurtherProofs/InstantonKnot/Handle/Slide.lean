/-
The coordinates of the handle are injective.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Arcs

/-!
# The coordinates of the handle are injective

On an arc of the handle the height determines the point, up to the reflection which exchanges the
two ends, and the norm of the coordinates tends to one as the height grows.

## Main result

* `FurtherProofs.InstantonKnot.Handle.injOn_slide`
-/

open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {p p' : ℝ × EuclideanSpace ℝ (Fin 3)} {s : ℝ}

theorem norm_offset (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ‖offset p‖ = √(spread p) := by
  rw [← norm_offset_sq, Real.sqrt_sq (norm_nonneg _)]

theorem slide_eq (h : 0 < spread p) : slide p =
    Real.exp (side p * reach (spread p)) • ((√(spread p))⁻¹ • offset p) := by
  rw [slide, Real.exp_sub, smul_smul, ← Real.log_sqrt h.le, Real.exp_log (Real.sqrt_pos.2 h),
    div_eq_mul_inv]

theorem norm_slide (h : 0 < spread p) : ‖slide p‖ = Real.exp (side p * reach (spread p)) := by
  rw [slide_eq h, norm_smul, norm_smul, norm_offset, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_exp, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne',
    mul_one]

theorem strictMonoOn_reach : StrictMonoOn reach (Ioo 0 (1 / 2)) := fun s hs s' hs' h => by
  refine div_lt_div_of_pos_right (Real.log_lt_log (div_pos (by linarith [hs.1])
    (by linarith [hs.2])) ?_) two_pos
  rw [div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [hs'.2])]
  linarith

/-- The distance from the centre grows with the distance from the ellipse. -/
theorem reach_add_le {c c' : ℝ} (h0 : 0 < c') (h : c' ≤ c) (hc : c ^ 2 < 1 / 2) :
    reach (c' ^ 2) + (c - c') / c ≤ reach (c ^ 2) := by
  have h1 : 0 < c := h0.trans_le h
  have h2 : c' ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h3 := Real.log_le_log (show 0 < 1 - 2 * c ^ 2 by linarith)
    (show 1 - 2 * c ^ 2 ≤ 1 - 2 * c' ^ 2 by linarith)
  have h4 := Real.log_le_sub_one_of_pos (div_pos h0 h1)
  rw [Real.log_div h0.ne' h1.ne'] at h4
  have h5 {c : ℝ} (hc : 0 < c) (hc' : c ^ 2 < 1 / 2) :
      reach (c ^ 2) = (Real.log 8 + 2 * Real.log c - Real.log (1 - 2 * c ^ 2)) / 2 := by
    rw [reach, Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num)
      (by positivity), Real.log_pow]
    norm_num
  rw [h5 h0 (by linarith), h5 h1 hc, sub_div c c' c, div_self h1.ne']
  linarith

/-- Along the arcs of the handle the distance from the middle falls with the height. -/
private theorem sq_lt_of_lt {t t' c c' m S S' L L' : ℝ} (ht : 0 ≤ t) (htt : t < t') (hm : |m| ≤ 1)
    (hS : S ^ 2 * (1 + c * m) = 1 + c * m - t ^ 2)
    (hS' : S' ^ 2 * (1 + c' * m) = 1 + c' * m - t' ^ 2) (hc : 0 < c') (hcc : c' ≤ c)
    (hc' : c' ≤ 1 / 2) (hct : 0 < t → c ≤ 1 / 2) (hct' : 1 / 2 ≤ t → c = c') (hcp : 0 < 1 + c * m)
    (hL : 0 < L') (hL' : L' ≤ 3 / 2) (hLL : L' + (c - c') / c ≤ L) :
    (S' * L') ^ 2 < (S * L) ^ 2 := by
  have hm' := neg_le_of_abs_le hm
  have hu' : 1 / 2 ≤ 1 + c' * m := by nlinarith
  have hL0 : L' ≤ L := le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hcc)
    (hc.le.trans hcc))) hLL
  have htt' : t ^ 2 < t' ^ 2 := pow_lt_pow_left₀ htt ht two_ne_zero
  rw [mul_pow, mul_pow]
  rcases ht.eq_or_lt with h | h
  · have h1 : S ^ 2 = 1 := mul_right_cancel₀ hcp.ne' (by rw [hS, ← h]; ring)
    have h2 : S' ^ 2 < 1 := by
      refine lt_of_mul_lt_mul_right ?_ (by linarith : 0 ≤ 1 + c' * m)
      rw [hS']
      linarith [sq_nonneg t]
    rw [h1]
    exact mul_lt_mul h2 (pow_le_pow_left₀ hL.le hL0 2) (by positivity) zero_le_one
  · have hu : 1 / 2 ≤ 1 + c * m := by nlinarith [hct h]
    have hd : 0 ≤ c - c' := sub_nonneg.2 hcc
    have h0 : c - c' = 0 ∨ t ^ 2 ≤ 1 / 4 ∧ 1 / 2 ≤ S ^ 2 := by
      rcases le_or_gt (1 / 2) t with h' | h'
      · exact .inl (sub_eq_zero.2 (hct' h'))
      · have h1 : t ^ 2 ≤ 1 / 4 := by nlinarith
        exact .inr ⟨h1, by nlinarith⟩
    have h1 : S' ^ 2 < S ^ 2 + (c - c') := by
      refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ (1 + c * m) * (1 + c' * m))
      have h2 : (c - c') * t ^ 2 ≤ (c - c') * ((1 + c * m) * (1 + c' * m)) := by
        rcases h0 with h0 | h0
        · rw [h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (by nlinarith) hd
      have h3 : 0 ≤ (1 + m) * ((c - c') * t ^ 2) := mul_nonneg (by linarith) (by positivity)
      have h4 := mul_lt_mul_of_pos_right htt' hcp
      linear_combination h2 + h3 + h4 + (1 + c * m) * hS' - (1 + c' * m) * hS
    have h2 : (S ^ 2 + (c - c')) * L' ^ 2 ≤ S ^ 2 * L ^ 2 := by
      rcases h0 with h0 | h0
      · rw [h0, add_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hL0 2) (sq_nonneg S)
      · have h3 : L' + 2 * (c - c') ≤ L := by
          refine le_trans (add_le_add_right ?_ _) hLL
          rw [le_div_iff₀ (hc.trans_le hcc)]
          nlinarith [hct h]
        have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg S)
        have h5 : 0 ≤ (c - c') * L' * (4 * S ^ 2 - L') :=
          mul_nonneg (by positivity) (by linarith)
        have h6 : 0 ≤ S ^ 2 * (c - c') ^ 2 := by positivity
        linarith
    exact (mul_lt_mul_of_pos_right h1 (by positivity)).trans_le h2

theorem depth_of_half_le {t : ℝ} (h : 1 / 2 ≤ t) : depth t = 1 / 8 := by
  rw [depth_of_pos (by linarith), ramp_of_half_le h, Real.log_one, sub_zero, one_div]

theorem sub_depth_le_spread (h : level p = 0) : 1 / 4 - depth p.1 ≤ spread p := by
  rcases (fst_nonneg h).eq_or_lt with h0 | h0
  · have h1 := sub_eq_zero.1 h
    rw [← h0, ramp_eq_zero_iff.2 rfl, eq_comm, bump_eq_zero_iff] at h1
    rwa [← h0, depth_of_nonpos le_rfl, sub_zero]
  · exact (spread_eq h h0).ge

theorem side_sq_mul (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    side p ^ 2 * (p.1 ^ 2 + 4 * p.2 0 ^ 2) = 4 * p.2 0 ^ 2 := by
  rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + 4 * p.2 0 ^ 2), ← mul_pow, side_mul_sqrt]
  ring

/-- Points with the same coordinates have the same direction from the ellipse. -/
theorem eq_of_slide_eq (h0 : 0 < spread p) (h0' : 0 < spread p') (h : slide p = slide p') :
    side p * reach (spread p) = side p' * reach (spread p') ∧
      (√(spread p))⁻¹ • offset p = (√(spread p'))⁻¹ • offset p' := by
  have h1 := congrArg norm h
  rw [norm_slide h0, norm_slide h0', Real.exp_eq_exp] at h1
  rw [slide_eq h0, slide_eq h0', h1] at h
  exact ⟨h1, smul_right_injective _ (Real.exp_ne_zero _) h⟩

private theorem not_fst_lt (hp : p ∈ tube) (hp' : p' ∈ tube) (h : slide p = slide p') :
    ¬p.1 < p'.1 := fun hlt => by
  obtain ⟨h0, h1⟩ := hp
  obtain ⟨h0', h1'⟩ := hp'
  have hσ : 0 < spread p := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread h0)
  have hσ' : 0 < spread p' := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread h0')
  have ht := fst_nonneg h0
  have ht' := ht.trans_lt hlt
  obtain ⟨h2, h3⟩ := eq_of_slide_eq hσ hσ' h
  have hc := Real.sqrt_pos.2 hσ
  have hc' := Real.sqrt_pos.2 hσ'
  have h4 : spread p' ≤ spread p := by
    rw [spread_eq h0' ht']
    linarith [sub_depth_le_spread h0, monotone_depth hlt.le]
  have h5 : √(spread p) * ((√(spread p))⁻¹ • offset p) 0 = p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1 :=
    mul_inv_cancel_left₀ hc.ne' _
  have h6 : √(spread p') * ((√(spread p))⁻¹ • offset p) 0 = p'.1 ^ 2 + 4 * p'.2 0 ^ 2 - 1 := by
    rw [h3]
    exact mul_inv_cancel_left₀ hc'.ne' _
  have h7 : |((√(spread p))⁻¹ • offset p) 0| ≤ 1 := by
    refine (PiLp.norm_apply_le ((√(spread p))⁻¹ • offset p) 0).trans ?_
    rw [norm_smul, norm_offset, norm_inv, Real.norm_eq_abs, abs_of_pos hc, inv_mul_cancel₀ hc.ne']
  refine (sq_lt_of_lt (S := side p) (S' := side p') ht hlt h7 ?_ ?_ hc' (Real.sqrt_le_sqrt h4) ?_
    (fun ht => ?_) (fun ht => ?_) ?_ (reach_pos (le_spread h0') h1')
      (reach_le hσ' (spread_le h0' ht')) ?_).ne (congrArg (· ^ 2) h2.symm)
  · rw [h5, add_sub_cancel, side_sq_mul]
    ring
  · rw [h6, add_sub_cancel, side_sq_mul]
    ring
  · rw [Real.sqrt_le_left (by norm_num)]
    exact (spread_le h0' ht').trans (by norm_num)
  · rw [Real.sqrt_le_left (by norm_num)]
    exact (spread_le h0 ht).trans (by norm_num)
  · have h8 : 0 < p.1 := by linarith
    rw [spread_eq h0 h8, spread_eq h0' ht', depth_of_half_le ht, depth_of_half_le (ht.trans hlt.le)]
  · rw [h5, add_sub_cancel]
    exact pos_of_spread_lt h1
  · have h8 := reach_add_le hc' (Real.sqrt_le_sqrt h4) ((Real.sq_sqrt hσ.le).trans_lt h1)
    rwa [Real.sq_sqrt hσ.le, Real.sq_sqrt hσ'.le] at h8

/-- **The coordinates of the handle are injective.** -/
theorem injOn_slide : InjOn slide tube := fun p hp p' hp' h => by
  have ht : p.1 = p'.1 := le_antisymm (not_lt.1 (not_fst_lt hp' hp h.symm))
    (not_lt.1 (not_fst_lt hp hp' h))
  obtain ⟨h0, h1⟩ := hp
  obtain ⟨h0', h1'⟩ := hp'
  have hσ : 0 < spread p := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread h0)
  have hσ' : 0 < spread p' := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread h0')
  obtain ⟨h2, h3⟩ := eq_of_slide_eq hσ hσ' h
  have h4 : spread p = spread p' := by
    rcases (fst_nonneg h0).eq_or_lt with h4 | h4
    · have h5 {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p.1 = 0) (h : spread p < 1 / 2) :
          side p ^ 2 = 1 := by
        have h5 := side_sq_mul p
        have h6 := pos_of_spread_lt h
        rw [hp, zero_pow two_ne_zero, zero_add] at h5 h6
        exact (mul_eq_right₀ h6.ne').1 h5
      have h6 := congrArg (· ^ 2) h2
      simp only [mul_pow, h5 h4.symm h1, h5 (ht ▸ h4.symm) h1', one_mul] at h6
      exact strictMonoOn_reach.injOn ⟨hσ, h1⟩ ⟨hσ', h1'⟩ ((pow_left_inj₀
        (reach_pos (le_spread h0) h1).le (reach_pos (le_spread h0') h1').le two_ne_zero).1 h6)
    · rw [spread_eq h0 h4, spread_eq h0' (ht ▸ h4), ht]
  rw [← h4] at h2 h3
  have h5 := smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.2 hσ).ne') h3
  have h6 := mul_right_cancel₀ (reach_pos (le_spread h0) h1).ne' h2
  have h7 (i : Fin 3) := PiLp.ext_iff.1 h5 i
  have h8 : p.1 ^ 2 + 4 * p.2 0 ^ 2 = p'.1 ^ 2 + 4 * p'.2 0 ^ 2 := sub_left_injective (h7 0)
  have h9 := side_mul_sqrt p
  rw [h6, h8, side_mul_sqrt] at h9
  refine Prod.ext ht (PiLp.ext fun i => mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_)
  fin_cases i
  exacts [h9.symm, h7 1, h7 2]

end FurtherProofs.InstantonKnot.Handle
