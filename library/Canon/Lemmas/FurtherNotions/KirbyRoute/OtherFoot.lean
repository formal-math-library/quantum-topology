/-
The points of a picture at the two feet of a handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists

/-!
# The other foot of a handle

In the picture of a family of bands, the cores that cross the sphere of the cut round one foot of a
handle are seen at both coupons of the handle, at corresponding points.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.isPicturePoint_invert`: a core that
  crosses the sphere is seen at the other foot.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.isPicturePoint_opposite`: the ribbons of
  the picture meet corresponding points of the two coupons.
-/

open Set RibbonGraphB
open Real (sin cos)
open scoped Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The points of the bases of the two coupons of a handle that are identified. -/
theorem invert_couponSquare {r : ℝ} (hr : 0 < r) (e top : Bool) (x : ℝ) :
    invert (couponSquare r e (x, level top)) = couponSquare r⁻¹ (!e) (1 - x, level top) := by
  have h1 : ‖couponSquare r e (x, level top)‖ ^ 2 = r ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq ((2 * x - 1) * (π / 4))
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    cases e <;> cases top <;> simp only [couponSquare, mirror, level] <;> simp <;>
      linear_combination r ^ 2 * h2
  have h3 : invert (couponSquare r e (x, level top)) =
      (r ^ 2)⁻¹ • couponSquare r e (x, level top) := by
    rw [← h1, invert, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero,
      vadd_eq_add, add_zero, one_div, inv_pow]
  have h4 : (2 * (1 - x) - 1) * (π / 4) = -((2 * x - 1) * (π / 4)) := by ring
  have h5 : (r ^ 2)⁻¹ * r = r⁻¹ := by field_simp
  rw [h3]
  ext j
  cases e <;> fin_cases j <;> simp only [couponSquare, mirror, h4, Real.sin_neg, Real.cos_neg] <;>
    simp
  · rw [← mul_assoc, h5]
  · rw [← h5]; ring
  · rw [← mul_assoc, h5]
  · rw [← h5]; ring

namespace OneHandlebody

variable {s t n : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front}

/-- The points of a core on a sphere of the cut lie on the bases of the coupon. -/
theorem IsStraight.exists_couponSquare_eq (hg : V.IsStraight ρ g) {i : Fin n} {y : ℝ}
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : ‖v‖ = ρ φ e)
    (h : φ e v ∈ V.region.trace {g i (y, 0)}) :
    ∃ top, ∃ x ∈ Ioo (0 : ℝ) 1, couponSquare (ρ φ e) e (x, level top) = v := by
  obtain ⟨k, hk, hk'⟩ := Region.exists_lift (hg.isBandGerm.1 i) h
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hg.exists_radial_lift hφ hv hk' hk
  have hr := hg.isCut.mem φ hφ e
  have hv2 : v 2 ≠ 0 := fun h => (abs_nonneg (v 0)).not_gt (by simpa [h] using h2)
  obtain ⟨top, htop⟩ : ∃ top, 0 < outward top * v 2 := by
    rcases lt_or_gt_of_ne hv2 with h | h
    · exact ⟨false, by simpa [outward] using h⟩
    · exact ⟨true, by simpa [outward] using h⟩
  exact ⟨top, RelativeHandlebody.exists_couponSquare_eq (by linarith [hr.1]) e hv h1 h2 htop⟩

variable {c : AttachingMap → ℝ}

/-- **The other foot.**  A core that crosses the sphere of the cut round one foot of a handle is
seen at the corresponding point of the other foot. -/
theorem IsStraight.isPicturePoint_invert (hg : V.IsStraight (cutRadius c) g) {i : Fin n} {y : ℝ}
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : ‖v‖ = cutRadius c φ e)
    (h : φ e v ∈ V.region.trace {g i (y, 0)}) :
    φ (!e) (invert v) ∈ V.region.trace {g i (y, 0)} ∧
      ∃ τ ν, V.IsPicturePoint (cutRadius c) g (φ (!e) (invert v)) τ ν := by
  have hr := hg.isCut.mem φ hφ e
  have hvs : v ∈ shell := by
    rw [← hv] at hr
    exact hr
  have h1 : φ (!e) (invert v) ∈ V.region.trace {g i (y, 0)} :=
    Region.mem_trace_of_rel h (Region.apply_mem_outside hφ (invert_mem_shell hvs)
      (apply_invert_mem_carrier hφ e hvs h.1.1)) (Or.inr ⟨φ, hφ, e, v, hvs, rfl, rfl⟩)
  obtain ⟨k, hk, hk'⟩ := Region.exists_lift (hg.isBandGerm.1 i) h1
  refine ⟨h1, _, _, .outside ⟨i, y, k, hk'.self_of_nhds.1, hk'.mono fun _ h => h.2, hk, rfl, rfl⟩
    fun ψ hψ d => ?_⟩
  rintro ⟨w, hw, e'⟩
  rw [mem_ball_zero_iff] at hw
  obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ d (!e) w
    (mem_closedBall_zero_iff.2 (hw.le.trans (hg.isCut.mem ψ hψ d).2.le)) _
    (mem_closedBall_of_mem_shell (invert_mem_shell hvs)) e'
  rw [norm_invert, hv, cutRadius_not] at hw
  exact lt_irrefl _ hw

/-- The picture meets corresponding points of the coupons of a handle. -/
theorem IsStraight.isPicturePoint_opposite (hg : V.IsStraight (cutRadius c) g) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {e top : Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∃ τ ν, V.IsPicturePoint (cutRadius c) g
      (φ e (couponSquare (cutRadius c φ e) e (x, level top))) τ ν) :
    ∃ τ ν, V.IsPicturePoint (cutRadius c) g
      (φ (!e) (couponSquare (cutRadius c φ !e) (!e) (1 - x, level top))) τ ν := by
  obtain ⟨τ, ν, h⟩ := h
  have hρ := hg.isCut
  have hr := hρ.mem φ hφ e
  have hr' := hρ.mem φ hφ (!e)
  have hr0 : 0 < cutRadius c φ e := by linarith [hr.1]
  have hq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  -- the legs on the floor and on the ceiling
  have key : ∀ (l : OuterLeg s t) (z : ℝ), outward l.1.1 * z ∈
      Icc (cutRadius c (V.legFoot l).1 (V.legFoot l).2 / 8) 1 →
      φ e (couponSquare (cutRadius c φ e) e (x, level top)) = V.outerPoint l z →
      ∃ τ ν, V.IsPicturePoint (cutRadius c) g
        (φ (!e) (couponSquare (cutRadius c φ !e) (!e) (1 - x, level top))) τ ν := by
    rintro ⟨⟨a, j, d⟩, hj⟩ z hz h
    obtain ⟨σ, hσ, h1⟩ := exists_legHeight_eq (hρ.mem _ (V.legFoot ⟨(a, j, d), hj⟩).1.2 d).2 a hz
    obtain ⟨rfl, rfl, -, h2⟩ := V.eq_of_outerLeg_eq_coupon (top := a) (d := d) hρ hj hσ hφ hq
      (by rw [h, ← h1]; rfl)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain rfl : x = 1 / 2 := h3
    obtain rfl : top = a := by
      revert h4
      cases top <;> cases a <;> simp [level]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, standardFoot_couponSquare_half]
    refine ⟨_, _, V.isPicturePoint_outerPoint (cutRadius c) g ⟨(top, j, !e), hj⟩ ?_⟩
    have hoo : outward top * outward top = 1 := by cases top <;> simp [outward]
    rw [show outward top * (outward top * cutRadius c (standardFoot j (if top then V.height else 0))
      (!e) / 8) = cutRadius c (standardFoot j (if top then V.height else 0)) (!e) / 8 by
        linear_combination (cutRadius c (standardFoot j (if top then V.height else 0)) (!e) / 8) *
          hoo]
    exact ⟨le_rfl, by linarith [hr'.2]⟩
  generalize hp : φ e (couponSquare (cutRadius c φ e) e (x, level top)) = p at h key
  cases h with
  | outside h _ =>
    obtain ⟨i, y, k, -, h1, h2, -⟩ := h
    have h3 := h1.self_of_nhds
    rw [id, h2, ← hp] at h3
    have h4 := (hg.isPicturePoint_invert hφ
      ((norm_couponSquare_eq_iff hr0 e hq).2 ⟨top, rfl⟩) h3).2
    rwa [invert_couponSquare hr0, ← cutRadius_not] at h4
  | @floor j hj d z hz hz' =>
    exact key ⟨(false, j, d), hj⟩ z ⟨by simpa [outward, legFoot] using le_neg.1 hz',
      by simpa [outward] using neg_le.1 hz⟩ rfl
  | @ceiling j hj d z hz hz' =>
    exact key ⟨(true, j, d), hj⟩ z ⟨by simpa [outward, legFoot] using hz,
      by simpa [outward] using hz'⟩ rfl

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
