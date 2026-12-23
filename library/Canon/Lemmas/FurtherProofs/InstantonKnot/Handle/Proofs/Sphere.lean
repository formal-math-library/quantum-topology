/-
The sphere that cuts the handle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Level
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The sphere across the handle

The map `turn` to the circle has the value `1` on the handle where the coordinate `x₀` vanishes.
These points form a sphere.

## Main result

* `FurtherProofs.InstantonKnot.Handle.isOfType_setOf_turn`
-/

open Set Metric

namespace FurtherProofs.InstantonKnot.Handle

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- In the tube, for `x₀ = 0`, the height is more than one half. -/
theorem half_lt_of_spread_lt (h0 : p.2 0 = 0) (ht : 0 < p.1) (hs : spread p < 1 / 4) :
    1 / 2 < p.1 := by
  rw [spread, h0] at hs
  by_contra! h
  nlinarith [sq_nonneg (p.2 1), sq_nonneg (p.2 2), mul_pos ht ht]

/-- The points of the handle at which `turn` has the value `1`. -/
theorem level_eq_zero_and_turn_eq_one_iff :
    level p = 0 ∧ turn p = 1 ↔ p.2 0 = 0 ∧ 0 < p.1 ∧ spread p = 1 / 8 := by
  constructor
  · rintro ⟨h, h1⟩
    have ht : p.1 ≠ 0 := fun ht => by
      rw [turn, if_pos ht] at h1
      norm_num at h1
    have h0 : p.2 0 = 0 := by
      have h2 : (p.1 : ℂ) ^ 2 + 4 * p.2 0 ^ 2 ≠ 0 := by
        have h3 : p.1 ^ 2 + 4 * p.2 0 ^ 2 ≠ 0 := by positivity
        exact_mod_cast h3
      rw [turn, if_neg ht, div_eq_one_iff_eq h2] at h1
      have h3 : p.1 * (2 * p.2 0) + 2 * p.2 0 * p.1 = 0 := by
        simpa [pow_two] using congrArg Complex.im h1
      exact (mul_eq_zero.1 (by linarith : p.1 * p.2 0 = 0)).resolve_left ht
    have hb : ramp p.1 = bump p := sub_eq_zero.1 h
    have ht' : 0 < p.1 := by
      refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) ht.symm
      rw [ramp_of_le (by linarith)] at hb
      linarith [bump_nonneg p]
    have hs : spread p < 1 / 4 :=
      not_le.1 fun h2 => (ramp_pos ht').ne' (hb.trans (bump_eq_zero_iff.2 h2))
    have hu : 0 < 1 / 4 - spread p := sub_pos.2 hs
    rw [ramp_of_half_le (half_lt_of_spread_lt h0 ht' hs).le, bump, expNegInvGlue,
      if_neg hu.not_ge, ← Real.exp_add, eq_comm, Real.exp_eq_one_iff, ← sub_eq_add_neg,
      sub_eq_zero] at hb
    have h2 := inv_eq_iff_eq_inv.1 hb.symm
    exact ⟨h0, ht', by linarith⟩
  · rintro ⟨h0, ht, hs⟩
    constructor
    · rw [level, ramp_of_half_le (half_lt_of_spread_lt h0 ht (by rw [hs]; norm_num)).le, bump, hs,
        expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
      norm_num
    · rw [turn, if_neg ht.ne', h0]
      simp [ht.ne']

/-- **The sphere across the handle.** -/
theorem isOfType_setOf_turn :
    Surface.IsOfType {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ turn p = 1} 0 0 0 := by
  have hk : √8 ^ 2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk1 : 1 < √8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hk0 : √8 ≠ 0 := by positivity
  have hv (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (v : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (v : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (v : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
    linarith
  have hv0 (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      0 < 1 + (v : EuclideanSpace ℝ (Fin 3)) 0 / √8 := by
    have h1 : -1 ≤ (v : EuclideanSpace ℝ (Fin 3)) 0 := by
      nlinarith [hv v, sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 1),
        sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 2)]
    have h2 : -1 < (v : EuclideanSpace ℝ (Fin 3)) 0 / √8 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  let e : {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ turn p = 1} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun p => ⟨!₂[√8 * (p.1.1 ^ 2 - 1), √8 * (2 * p.1.2 1), √8 * (2 * p.1.2 2)], by
        obtain ⟨h0, -, h⟩ := level_eq_zero_and_turn_eq_one_iff.1 p.2
        rw [spread, h0] at h
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        show (√8 * (p.1.1 ^ 2 - 1)) ^ 2 + (√8 * (2 * p.1.2 1)) ^ 2 + (√8 * (2 * p.1.2 2)) ^ 2 = 1
        simp only [mul_pow √8, hk]
        linarith⟩
      invFun := fun v => ⟨(√(1 + (v : EuclideanSpace ℝ (Fin 3)) 0 / √8),
          !₂[0, (v : EuclideanSpace ℝ (Fin 3)) 1 / √8 / 2,
            (v : EuclideanSpace ℝ (Fin 3)) 2 / √8 / 2]), by
        refine level_eq_zero_and_turn_eq_one_iff.2 ⟨rfl, Real.sqrt_pos.2 (hv0 v), ?_⟩
        show (√(1 + (v : EuclideanSpace ℝ (Fin 3)) 0 / √8) ^ 2 + 4 * 0 ^ 2 - 1) ^ 2 +
          4 * ((v : EuclideanSpace ℝ (Fin 3)) 1 / √8 / 2) ^ 2 +
            4 * ((v : EuclideanSpace ℝ (Fin 3)) 2 / √8 / 2) ^ 2 = 1 / 8
        rw [Real.sq_sqrt (hv0 v).le]
        have h := hv v
        simp only [div_pow, hk, add_sub_cancel_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, add_zero]
        linarith⟩
      left_inv := fun p => by
        obtain ⟨h0, h1, -⟩ := level_eq_zero_and_turn_eq_one_iff.1 p.2
        refine Subtype.ext (Prod.ext ?_ (PiLp.ext fun i => ?_))
        · show √(1 + √8 * (p.1.1 ^ 2 - 1) / √8) = p.1.1
          rw [mul_div_cancel_left₀ _ hk0, add_sub_cancel, Real.sqrt_sq h1.le]
        · fin_cases i
          · exact h0.symm
          · show √8 * (2 * p.1.2 1) / √8 / 2 = p.1.2 1
            rw [mul_div_cancel_left₀ _ hk0, mul_div_cancel_left₀ _ two_ne_zero]
          · show √8 * (2 * p.1.2 2) / √8 / 2 = p.1.2 2
            rw [mul_div_cancel_left₀ _ hk0, mul_div_cancel_left₀ _ two_ne_zero]
      right_inv := fun v => by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i
        · show √8 * (√(1 + (v : EuclideanSpace ℝ (Fin 3)) 0 / √8) ^ 2 - 1) = _
          rw [Real.sq_sqrt (hv0 v).le, add_sub_cancel_left, mul_div_cancel₀ _ hk0]
          rfl
        · show √8 * (2 * ((v : EuclideanSpace ℝ (Fin 3)) 1 / √8 / 2)) = _
          rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ hk0]
          rfl
        · show √8 * (2 * ((v : EuclideanSpace ℝ (Fin 3)) 2 / √8 / 2)) = _
          rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ hk0]
          rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact Surface.isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))

end FurtherProofs.InstantonKnot.Handle
