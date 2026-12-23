/-
The attaching link of the product handlebody as a set.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder

/-!
# The strips of the identity

The attaching link of the product `M_n × [0, 1]` is drawn as the set of all points outside the feet
that lie in the plane `y = 0` and in one of `2 n` vertical strips, two for each handle.

## Main results

* `FurtherNotions.RelativeHandlebody.mem_trace_cylinder`.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The point `w`, in the coordinates of a foot on the floor, lies in the strip over that foot. -/
def InStrip (w : Space) : Prop :=
  w 1 = 0 ∧ |w 0| ≤ 2 * stripWidth (w 2 / 8)

/-- The rays of the strip have a slope of at most `1 / 4`. -/
theorem abs_slope_le_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : |slope t| ≤ 1 / 4 := by
  rw [slope, abs_div, abs_of_pos (by positivity : 0 < 3 + t ^ 2), div_le_iff₀ (by positivity)]
  nlinarith [sq_abs t, abs_nonneg t]

/-- The points of the strip satisfy the equations of the strip. -/
theorem inStrip_strip {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (ht : |t| ≤ 1) :
    InStrip (strip r t) := by
  have hm := stripHeight_mem (s := r) (by linarith [hr.1]) (by linarith [hr.2]) t
  have hW := stripWidth_pos hm.1 hm.2
  refine ⟨rfl, ?_⟩
  rw [show strip r t 2 / 8 = stripHeight r t from mul_div_cancel_left₀ _ (by norm_num)]
  show |8 * (slope t * stripWidth (stripHeight r t))| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  nlinarith [abs_slope_le_of_abs_le ht]

/-- The identification of the collars of the feet on the floor keeps the strip. -/
theorem inStrip_invert {v : Space} (hv : v ∈ shell) (h : InStrip v) :
    InStrip (invert v) := by
  have k1 := (le_abs_self _).trans (abs_apply_two_le (mem_closedBall_of_mem_shell hv))
  have k2 := (le_abs_self _).trans
    (abs_apply_two_le (mem_closedBall_of_mem_shell (invert_mem_shell hv)))
  have hpos : 0 < (‖v‖ ^ 2)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell hv)) 2)
  obtain ⟨h1, h0⟩ := h
  rw [stripWidth_of_le (by linarith)] at h0
  refine ⟨by rw [invert_apply, h1, mul_zero], ?_⟩
  rw [stripWidth_of_le (by linarith), invert_apply, invert_apply, abs_mul, abs_of_pos hpos]
  nlinarith

/-- The identification of the collars of the feet on the ceiling keeps the strip. -/
theorem inStrip_raise_invert {v : Space} (hv : v ∈ shell) (h : InStrip (raise 16 v)) :
    InStrip (raise 16 (invert v)) := by
  have k1 := (neg_abs_le _).trans' (neg_le_neg (abs_apply_two_le (mem_closedBall_of_mem_shell hv)))
  have k2 := (neg_abs_le _).trans' (neg_le_neg
    (abs_apply_two_le (mem_closedBall_of_mem_shell (invert_mem_shell hv))))
  have hpos : 0 < (‖v‖ ^ 2)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell hv)) 2)
  obtain ⟨h1, h0⟩ := h
  rw [raise_apply_one] at h1
  rw [raise_apply_zero, raise_apply_two, stripWidth_of_ge (by linarith)] at h0
  refine ⟨by rw [raise_apply_one, invert_apply, h1, mul_zero], ?_⟩
  rw [raise_apply_zero, raise_apply_two, stripWidth_of_ge (by linarith), invert_apply,
    invert_apply, abs_mul, abs_of_pos hpos]
  nlinarith

/-- Every slope of at most `1 / 4` occurs in the strip. -/
theorem exists_slope_eq {m : ℝ} (hm : |m| ≤ 1 / 4) : ∃ t, |t| ≤ 1 ∧ slope t = m := by
  have h := abs_le.1 hm
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    contDiff_slope.continuous.continuousOn (show m ∈ Icc (slope (-1)) (slope 1) by
      constructor <;> norm_num [slope] <;> linarith)
  exact ⟨t, abs_le.2 ht, e⟩

/-- A point outside the unit ball on the ray with parameter `t` has at least the height of the point
of the unit sphere on this ray. -/
theorem one_le_mul_raySize {v : Space} {z t : ℝ} (hz : 0 ≤ z) (h0 : v 0 = 8 * (slope t * z))
    (h1 : v 1 = 0) (h2 : v 2 ^ 2 = (8 * z) ^ 2) (h : 1 ≤ ‖v‖) : 1 / (8 * raySize t) ≤ z := by
  have hc := raySize_pos t
  have e : ‖v‖ ^ 2 = (8 * z * raySize t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h0, h1, h2, mul_pow, mul_pow _ (raySize t), sq_raySize]
    ring
  have e' : ‖v‖ = 8 * z * raySize t :=
    (sq_eq_sq₀ (norm_nonneg v) (by positivity)).1 e
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- A point of the strip outside the feet has parameters. -/
theorem exists_strip_eq {w : Space} (h0 : 0 < w 2) (h2 : w 2 < 16) (hw : InStrip w)
    (n0 : 1 ≤ ‖w‖) (n2 : 1 ≤ ‖raise (-16) w‖) :
    ∃ r ∈ Icc (0 : ℝ) (1 / 2), ∃ t, |t| ≤ 1 ∧ strip r t = w := by
  have hW := stripWidth_pos (z := w 2 / 8) (by linarith) (by linarith)
  obtain ⟨t, ht, hm⟩ := exists_slope_eq (m := w 0 / (8 * stripWidth (w 2 / 8))) (by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * stripWidth (w 2 / 8)),
      div_le_iff₀ (by positivity)]
    linarith [hw.2])
  have hw0 : w 0 = 8 * (slope t * stripWidth (w 2 / 8)) := by
    rw [hm]
    field_simp
  have hc : 1 / (8 * raySize t) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_raySize t])
  have k0 : stripHeight 0 t ≤ w 2 / 8 := by
    rw [stripHeight_of_le (by norm_num), mul_zero, Real.exp_zero]
    obtain h | h := le_total (w 2 / 8) (1 / 2)
    · rw [stripWidth_of_le h] at hw0
      exact one_le_mul_raySize (by linarith) hw0 hw.1 (by ring) n0
    · linarith
  have k1 : w 2 / 8 ≤ stripHeight (1 / 2) t := by
    rw [stripHeight_of_ge (by norm_num), show (2 : ℝ) - 4 * (1 / 2) = 0 by norm_num, Real.exp_zero]
    obtain h | h := le_total (3 / 2) (w 2 / 8)
    · rw [stripWidth_of_ge h] at hw0
      have := one_le_mul_raySize (v := raise (-16) w) (z := 2 - w 2 / 8) (by linarith)
        (by rw [raise_apply_zero, hw0]) (by rw [raise_apply_one, hw.1])
        (by rw [raise_apply_two]; ring) n2
      linarith
    · linarith
  have hcont : Continuous fun r => stripHeight r t :=
    contDiff_stripHeight.continuous.comp (by fun_prop : Continuous fun r : ℝ => (r, t))
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont.continuousOn
    ⟨k0, k1⟩
  have e' : stripHeight r t = w 2 / 8 := e
  refine ⟨r, hr, t, ht, ?_⟩
  ext j
  fin_cases j
  · exact (congrArg (fun z => 8 * (slope t * stripWidth z)) e').trans hw0.symm
  · exact hw.1.symm
  · exact (congrArg (8 * ·) e').trans (mul_div_cancel₀ _ (by norm_num))

variable {n i : ℕ}

/-- The points of the strip over a foot, outside the feet, belong to the drawing of the attaching
link. -/
theorem standardFoot_mem_trace_cylinder (hi : i < n) (b : Bool) {w : Space}
    (h0 : 0 < w 2) (h2 : w 2 < 16) (hw : InStrip w) (n0 : 1 ≤ ‖w‖) (n2 : 1 ≤ ‖raise (-16) w‖) :
    standardFoot i 0 b w ∈ (Handlebody.cylinder n).trace := by
  obtain ⟨r, hr, t, ht, rfl⟩ := exists_strip_eq h0 h2 hw n0 n2
  have hm := standardFoot_strip_mem_outside n i b (s := r) (by linarith [hr.1])
    (by linarith [hr.2]) t
  refine (Region.mem_trace_iff_point (x₀ := cylinderPoint n) hm).2 ?_
  cases b
  · refine ⟨⟨i, hi⟩, ((0 : ℤ) : ℝ) + r, t, ht, ?_⟩
    exact cylinderBand_of_left hi 0 (by linarith [hr.1]) (by linarith [hr.2]) t
  · refine ⟨⟨i, hi⟩, ((0 : ℤ) : ℝ) - r, t, ht, ?_⟩
    exact cylinderBand_of_right hi 0 (by linarith [hr.1]) (by linarith [hr.2]) t

/-- The attaching link of the product is drawn as the set of the points outside the feet that lie in
the strips over the feet. -/
theorem mem_trace_cylinder {p : Space} : p ∈ (Handlebody.cylinder n).trace ↔
    p ∈ (cylinderBase n).region.outside ∧ ∃ i < n, ∃ b w, InStrip w ∧ standardFoot i 0 b w = p := by
  constructor
  · rintro ⟨hp, i, s, t, ht, e⟩
    refine ⟨hp, i, i.2, ?_⟩
    obtain ⟨b, r, hr, -, -, e'⟩ := exists_cylinderBand_eq n i s t
    have hm := standardFoot_strip_mem_outside n i b (s := r) (by linarith [hr.1])
      (by linarith [hr.2]) t
    have hs := inStrip_strip hr ht
    have h := (e'.symm.trans e).trans (Region.point_of_mem (x₀ := cylinderPoint n) hp).symm
    rw [Region.point_eq_point_iff hm hp] at h
    obtain h | ⟨φ, hφ, d, v, hv, h, rfl⟩ := h
    · exact ⟨b, _, hs, h⟩
    have k1 := (abs_apply_le (mem_closedBall_of_mem_shell hv) 0).trans_lt
      (by norm_num : (2 : ℝ) < 4)
    have k2 := (abs_strip_apply_zero_lt (s := r) (by linarith [hr.1]) (by linarith [hr.2]) t).le
    obtain (⟨k, -, rfl⟩ | hφ) | ⟨k, -, rfl⟩ := hφ
    · obtain ⟨hk, rfl⟩ := eq_of_standardFoot_apply_zero k2 k1 (congrArg (fun p : Space => p 0) h)
      subst hk
      rw [standardFoot_injective _ _ _ h] at hs
      exact ⟨!b, _, inStrip_invert hv hs, rfl⟩
    · exact hφ.elim
    · obtain ⟨hk, rfl⟩ := eq_of_standardFoot_apply_zero k2 k1 (congrArg (fun p : Space => p 0) h)
      subst hk
      rw [standardFoot_injective _ _ _ (h.trans (standardFoot_two _ _ _))] at hs
      exact ⟨!b, _, inStrip_raise_invert hv hs, (standardFoot_two _ _ _).symm⟩
  · rintro ⟨hp, i, hi, b, w, hw, rfl⟩
    have hz : 0 < w 2 ∧ w 2 < 16 := by
      have h := (OneHandlebody.mem_region_carrier _).1 hp.1
      rw [standardFoot_apply_two, zero_add] at h
      have h2 : w 2 / 8 < 2 := h.2
      exact ⟨by linarith [h.1], by linarith⟩
    have hv : raise 16 (raise (-16) w) = w := by
      rw [raise_raise, neg_add_cancel, raise_zero, id]
    have hout : ∀ z v, z = 0 ∨ z = 2 → standardFoot i z b v = standardFoot i 0 b w →
        1 / 2 < ‖v‖ := by
      intro z v hz h
      by_contra hle
      exact hp.2 (mem_biUnion (standardFoot_mem_cylinderBase_feet hi hz)
        (mem_iUnion.2 ⟨b, v, mem_closedBall_zero_iff.2 (not_lt.1 hle), h⟩))
    have n0 := hout 0 w (Or.inl rfl) rfl
    have n2 := hout 2 (raise (-16) w) (Or.inr rfl) (by rw [standardFoot_two, hv])
    have hlt : ∀ v : Space, 1 ≤ v 2 ∨ v 2 ≤ -1 → 1 ≤ ‖v‖ := fun v hv =>
      (le_abs.2 (hv.imp_right fun h => by linarith)).trans (PiLp.norm_apply_le v 2)
    obtain h0 | h0 := le_or_gt 1 ‖w‖
    · obtain h2 | h2 := le_or_gt 1 ‖raise (-16) w‖
      · exact standardFoot_mem_trace_cylinder hi b hz.1 hz.2 hw h0 h2
      · have hs : raise (-16) w ∈ shell := ⟨n2, by linarith⟩
        have k1 := abs_le.1 (abs_apply_two_le (mem_closedBall_of_mem_shell (invert_mem_shell hs)))
        have k2 : invert (raise (-16) w) 2 < 0 := by
          rw [invert_apply]
          refine mul_neg_of_pos_of_neg (inv_pos.2 (pow_pos (by linarith) 2)) ?_
          rw [raise_apply_two]
          linarith [hz.2]
        have hm := standardFoot_mem_trace_cylinder hi (!b)
          (w := raise 16 (invert (raise (-16) w))) (by rw [raise_apply_two]; linarith)
          (by rw [raise_apply_two]; linarith) (inStrip_raise_invert hs (by rwa [hv]))
          (hlt _ (Or.inl (by rw [raise_apply_two]; linarith))) (by
            rw [raise_raise, add_neg_cancel, raise_zero, id, norm_invert]
            exact (one_le_inv₀ (by linarith)).2 h2.le)
        refine Region.mem_trace_of_rel hm hp (Region.Rel.symm (Or.inr ⟨_,
          standardFoot_mem_cylinderBase_feet hi (Or.inr rfl), b, _, hs, ?_, ?_⟩))
        · rw [standardFoot_two, hv]
        · rw [standardFoot_two]
    · have hs : w ∈ shell := ⟨n0, by linarith⟩
      have k1 := abs_le.1 (abs_apply_two_le (mem_closedBall_of_mem_shell (invert_mem_shell hs)))
      have k2 : 0 < invert w 2 := by
        rw [invert_apply]
        exact mul_pos (inv_pos.2 (pow_pos (by linarith) 2)) hz.1
      have hm := standardFoot_mem_trace_cylinder hi (!b) k2 (by linarith) (inStrip_invert hs hw)
        (by
          rw [norm_invert]
          exact (one_le_inv₀ (by linarith)).2 h0.le)
        (hlt _ (Or.inr (by rw [raise_apply_two]; linarith)))
      exact Region.mem_trace_of_rel hm hp (Region.Rel.symm (Or.inr ⟨_,
        standardFoot_mem_cylinderBase_feet hi (Or.inl rfl), b, _, hs, rfl, rfl⟩))

end FurtherNotions.RelativeHandlebody

end
