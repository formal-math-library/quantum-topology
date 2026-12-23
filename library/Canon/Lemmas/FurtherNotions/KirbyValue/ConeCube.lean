/-
The part of a cone round a foot that is drawn in a cube.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Coupons
import Canon.Lemmas.FurtherNotions.KirbyValue.FootChart

/-!
# The points in the chart of a foot

The chart of `KirbyValue.FootChart` carries a cube into a ball round an upright foot.  Here are the
points of its image: the part of the shell over the square of directions, and the vertical segment
on the other side of the coupon.

## Main results

* `FurtherNotions.RelativeHandlebody.IsUprightFoot.toCube_mem_footCube_iff`: the image in the
  coordinates of the ball.
* `FurtherNotions.RelativeHandlebody.IsFootProfile.mem_image_of_mem_shell`,
  `FurtherNotions.RelativeHandlebody.IsFootProfile.single_mem_image_iff`: points of the image.
-/

open Set Function Metric RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {φ : AttachingMap} {e top : Bool} {r₀ H c a b : ℝ} {k l : ℝ → ℝ}

/-- The chart carries the cube into the ball of radius `b`. -/
theorem IsFootProfile.norm_le (h : IsFootProfile top c a b k l) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : ‖coneChart k l q‖ ≤ b := by
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  have h2 := h.le q.2.2 ⟨hq.1.2.2, hq.2.2.2⟩
  exact norm_coneChart_le (by rw [abs_of_pos (h1.pos _)]; exact h2.1) h2.2

/-- The image of the cube in the coordinates of the ball. -/
theorem IsUprightFoot.toCube_mem_footCube_iff (hup : IsUprightFoot φ e r₀) (hH : 0 < H)
    (h : IsFootProfile top c a b k l) (hb : b ≤ 2) {p : Space} :
    toCube H p ∈ footCube H (φ e 0) r₀ k l '' Icc 0 1 ↔
      ∃ v, φ e v = p ∧ ‖v‖ ≤ b ∧ mirror e v ∈ coneChart k l '' Icc 0 1 := by
  have key : ∀ v, ‖v‖ ≤ b → φ e 0 + r₀ • mirror e v = φ e v := fun v hv =>
    (hup.2 v (mem_closedBall_zero_iff.2 (hv.trans hb))).symm
  constructor
  · rintro ⟨q, hq, h1⟩
    have h2 : ‖mirror e (coneChart k l q)‖ ≤ b := by
      rw [norm_mirror]
      exact h.norm_le hq
    refine ⟨mirror e (coneChart k l q), ?_, h2, q, hq, (mirror_mirror _ _).symm⟩
    rw [← key _ h2, mirror_mirror]
    have h3 := congrArg (fromCube H) h1
    rwa [footCube, fromCube_toCube hH, fromCube_toCube hH] at h3
  · rintro ⟨v, rfl, hv, q, hq, h1⟩
    refine ⟨q, hq, ?_⟩
    rw [footCube, h1, key v hv]

/-- The part of the shell over the square of directions. -/
theorem IsFootProfile.mem_image_of_mem_shell (h : IsFootProfile top c a b k l) (ha : 0 < a)
    (hab : a < b) {v : Space} (h0 : |v 0| ≤ 2 * (outward top * v 2))
    (h1 : |v 1| ≤ 2 * (outward top * v 2)) (hv : ‖v‖ ∈ Icc a b) :
    v ∈ coneChart k l '' Icc 0 1 := by
  obtain ⟨q, hq, rfl⟩ : v ∈ shellBox top a b '' Icc 0 1 := by
    rw [image_shellBox top ha hab]
    exact ⟨h0, h1, hv⟩
  obtain ⟨δ, hδ, h2⟩ := h.exists_eq_shellBox
  have h3 : 0 ≤ q.2.2 := hq.1.2.2
  have h4 : q.2.2 ≤ 1 := hq.2.2.2
  have h5 := level_mem_Icc top
  exact ⟨squeeze top q, ⟨⟨hq.1.1, hq.1.2.1, div_nonneg (add_nonneg h5.1 h3) two_pos.le⟩, hq.2.1,
    hq.2.2.1, (div_le_one two_pos).2 (by linarith [h5.2])⟩, h2 q ⟨by linarith, by linarith⟩⟩

/-- The vertical segment on the other side. -/
theorem IsFootProfile.single_mem_image_iff (h : IsFootProfile top c a b k l) {r : ℝ} (hr : 0 ≤ r) :
    EuclideanSpace.single 2 (outward (!top) * r) ∈ coneChart k l '' Icc 0 1 ↔
      r ≤ outward (!top) * l (level !top) := by
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  have hmono := h1.strictMono
  have key : EuclideanSpace.single 2 (outward (!top) * r) ∈ coneChart k l '' Icc 0 1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, l t = outward (!top) * r := by
    constructor
    · rintro ⟨q, hq, h2⟩
      have e0 : coneChart k l q 0 = 0 := by rw [h2]; simp
      have e1 : coneChart k l q 1 = 0 := by rw [h2]; simp
      have e2 : coneChart k l q 2 = outward (!top) * r := by rw [h2]; simp
      have hb := (inv_pos.2 (boxLength_pos q)).ne'
      have hk := (h1.pos q.2.2).ne'
      rw [coneChart_zero, mul_eq_zero_iff_left hb, mul_eq_zero_iff_left hk] at e0
      rw [coneChart_one, mul_eq_zero_iff_left hb, mul_eq_zero_iff_left hk] at e1
      refine ⟨q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, ?_⟩
      rw [← e2, coneChart_two, boxLength, e0, e1]
      simp
    · rintro ⟨t, ht, h2⟩
      refine ⟨(1 / 2, 1 / 2, t), ⟨⟨by norm_num, by norm_num, ht.1⟩, by norm_num, by norm_num, ht.2⟩,
        ?_⟩
      ext i
      fin_cases i
      · show (boxLength _)⁻¹ * (k t * (4 * (1 / 2) - 2)) = (0 : ℝ)
        norm_num
      · show (boxLength _)⁻¹ * (k t * (2 - 4 * (1 / 2))) = (0 : ℝ)
        norm_num
      · show (boxLength _)⁻¹ * l t = outward (!top) * r
        norm_num [boxLength, h2]
  have h3 : 0 < outward top * l (level top) := by
    obtain ⟨δ, hδ, h4⟩ := h.exists_radius
    have h5 := level_mem_Icc top
    have h6 := (h4 (level top) ⟨by linarith [h5.1], by linarith [h5.2]⟩).2
    rw [add_self_div_two] at h6
    rw [h6, ← mul_assoc, outward_mul_self, one_mul]
    exact h1.pos _
  rw [key]
  have hc := h1.contDiff_snd.continuous
  cases top
  · simp only [outward, level, Bool.not_false, if_true, one_mul, if_false, Bool.false_eq_true]
      at h3 ⊢
    refine ⟨fun ⟨t, ht, h4⟩ => h4 ▸ hmono.monotone ht.2, fun h4 => ?_⟩
    exact intermediate_value_Icc zero_le_one hc.continuousOn ⟨by linarith, h4⟩
  · simp only [outward, level, Bool.not_true, if_true, one_mul, if_false, Bool.false_eq_true,
      neg_mul] at h3 ⊢
    refine ⟨fun ⟨t, ht, h4⟩ => le_neg.1 (h4 ▸ hmono.monotone ht.1), fun h4 => ?_⟩
    exact intermediate_value_Icc zero_le_one hc.continuousOn ⟨le_neg.1 h4, by linarith⟩

end FurtherNotions.RelativeHandlebody

end
