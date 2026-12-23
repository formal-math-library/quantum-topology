/-
The coupon of a picture in the cube of its foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.FootChart

/-!
# The coupon in the cube of a foot

A set in the ball of a foot which contains a point of its coupon meets no other coupon of the
picture.  The legs of the coupon lie in the cube of the foot.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.coupons_inter_nonempty`: the coupons that meet such a
  set.
* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_coneChart_eq`: the legs in the cube.
-/

open Set Function Metric RibbonGraphB CategoryTheory

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {s t n : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {C : Type*} [Category C] {X : C}
  {u u' : AttachingMap → Bool → Arrow C} {φ : AttachingMap} {e : Bool} {K : Set (ℝ × ℝ × ℝ)}
  {q₀ : ℝ × ℝ}

namespace OneHandlebody

/-- **The coupons that meet a set in a foot**: there is only that of the foot. -/
theorem coupons_inter_nonempty (hρ : V.IsCut ρ) (hφ : φ ∈ V.region.feet) {b : ℝ} (hb : b ≤ 2)
    (hK : K ⊆ toCube V.height '' (φ e '' closedBall 0 b)) (hq₀ : q₀ ∈ unitSquare)
    (h₀ : toCube V.height (φ e (couponSquare (ρ φ e) e q₀)) ∈ K) :
    {w | w ∈ (V.picture ρ g X u).2 ∧ (range w.1 ∩ K).Nonempty} =
      {(unitSquare.domRestrict fun q => toCube V.height (φ e (couponSquare (ρ φ e) e q)),
        u φ e)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨φ, hφ, e, rfl⟩, _, ⟨⟨q₀, hq₀⟩, rfl⟩, h₀⟩)
  rintro _ ⟨⟨ψ, hψ, d, rfl⟩, _, ⟨⟨q, hq⟩, rfl⟩, h⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := hK h
  have hr := hρ.mem ψ hψ d
  obtain ⟨rfl, rfl, -⟩ := V.isFeet.injective φ hφ ψ hψ e d v (closedBall_subset_closedBall hb hv) _
    (mem_closedBall_zero_iff.2 ((norm_couponSquare_le (by linarith [hr.1]) d hq).trans hr.2.le))
    (V.injective_toCube h)
  rfl

/-- The other coupons do not see the colour of that of the foot. -/
theorem mem_coupons_of_disjoint {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (V.picture ρ g X u).2) (hK : Disjoint (range w.1) K) (hq₀ : q₀ ∈ unitSquare)
    (h₀ : toCube V.height (φ e (couponSquare (ρ φ e) e q₀)) ∈ K)
    (hu : ∀ ψ d, (ψ, d) ≠ (φ, e) → u' ψ d = u ψ d) : w ∈ (V.picture ρ g X u').2 := by
  obtain ⟨ψ, hψ, d, rfl⟩ := hw
  refine ⟨ψ, hψ, d, ?_⟩
  rw [hu]
  intro h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  exact disjoint_left.1 hK ⟨⟨q₀, hq₀⟩, rfl⟩ h₀

end OneHandlebody

end

/-- **The legs of a coupon lie in the cube of the foot.** -/
theorem IsFootProfile.exists_coneChart_eq {top : Bool} {c a b : ℝ} {k l : ℝ → ℝ}
    (h : IsFootProfile top c a b k l) {w : Space} (h1 : w 1 = 0) (h0 : |w 0| < |w 2|)
    (h2 : 0 < outward top * w 2) (hw : ‖w‖ ∈ Icc c a) :
    ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, coneChart k l q = w := by
  obtain ⟨⟨u, v, hp, -, -⟩, ⟨δ, hδ, hr⟩, -, -⟩ := h
  have ho : outward top * outward top = 1 := by cases top <;> norm_num [outward]
  -- the coupon ends at the height `t₀`, and the conical half begins at the height `1 / 2`
  obtain ⟨t₀, ht₀, hk₀, hl₀⟩ : ∃ t ∈ Icc (0 : ℝ) 1, k t = c ∧ l t = outward top * c := by
    have hlt := sub_pos.2 hp.lt
    cases top
    · have h3 := left_mem_Icc.2 hp.lt.le
      refine ⟨u, ⟨hp.zero_lt.le, (hp.lt.trans hp.lt_one).le⟩, hp.fst_eq u h3,
        mul_right_cancel₀ hlt.ne' ((hp.snd_eq u h3).trans ?_)⟩
      simp only [outward, Bool.false_eq_true, if_false]
      ring
    · have h3 := right_mem_Icc.2 hp.lt.le
      refine ⟨v, ⟨(hp.zero_lt.trans hp.lt).le, hp.lt_one.le⟩, hp.fst_eq v h3,
        mul_right_cancel₀ hlt.ne' ((hp.snd_eq v h3).trans ?_)⟩
      simp only [outward, if_true]
      ring
  have hc : 0 < c := hk₀ ▸ hp.pos t₀
  have ha : 0 < a := hc.trans_le (hw.1.trans hw.2)
  obtain ⟨hk₁, hl₁⟩ : k (1 / 2) = a ∧ l (1 / 2) = outward top * a := by
    have h3 := hr (level !top) ⟨by linarith [(level_mem_Icc !top).1],
      by linarith [(level_mem_Icc !top).2]⟩
    rw [show (level top + level !top) / 2 = 1 / 2 by cases top <;> norm_num [level]] at h3
    have h4 : k (1 / 2) = a := by
      rw [h3.1]
      cases top
      · simp [level, boxRadius_one b ha]
      · simp [level, boxRadius_zero ha]
    exact ⟨h4, by rw [h3.2, h4]⟩
  -- the slope of the leg in the chart, and its length
  have hw2 : w 2 ≠ 0 := right_ne_zero_of_mul h2.ne'
  set σ := w 0 / w 2 with hσ
  have hσ0 : σ * w 2 = w 0 := div_mul_cancel₀ _ hw2
  have hσ1 : |σ| < 1 := by
    rw [hσ, abs_div]
    exact (div_lt_one (abs_pos.2 hw2)).2 h0
  let m : ℝ → ℝ := fun t => σ * (l t / k t)
  let F : ℝ → ℝ := fun t => outward top * l t * (√(1 + σ ^ 2) / √(m t ^ 2 + 1))
  have hm : Continuous m := continuous_const.mul
    (hp.contDiff_snd.continuous.div hp.contDiff_fst.continuous fun t => (hp.pos t).ne')
  have hF : Continuous F := (continuous_const.mul hp.contDiff_snd.continuous).mul
    (continuous_const.div (by fun_prop) fun t => (Real.sqrt_pos.2 (by positivity)).ne')
  have hFr : ∀ t r, 0 < r → k t = r → l t = outward top * r → F t = r := by
    intro t r hr hk hl
    have h3 : m t ^ 2 + 1 = 1 + σ ^ 2 := by
      have : m t ^ 2 = σ ^ 2 * (outward top * outward top) := by
        simp only [m, hk, hl]
        field_simp
      rw [this, ho]
      ring
    simp only [F]
    rw [h3, div_self (Real.sqrt_pos.2 (by positivity)).ne', hl, ← mul_assoc, ho]
    ring
  obtain ⟨t, ht, hFt⟩ : ‖w‖ ∈ F '' uIcc t₀ (1 / 2) := by
    refine intermediate_value_uIcc hF.continuousOn ?_
    rw [hFr t₀ c hc hk₀ hl₀, hFr _ a ha hk₁ hl₁]
    exact Icc_subset_uIcc hw
  have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ ⟨by norm_num, by norm_num⟩ ht
  have hkt := hp.pos t
  have hmt : |m t| < 2 := by
    have h3 : |l t / k t| < 2 := by
      rw [abs_div, abs_of_pos hkt]
      exact (div_lt_iff₀ hkt).2 (hp.abs_lt t ht')
    simp only [m]
    rw [abs_mul]
    nlinarith [abs_nonneg σ, abs_nonneg (l t / k t)]
  have hG : boxLength (1 / 2, (m t + 2) / 4, t) = √(m t ^ 2 + 1) := by
    rw [boxLength]
    congr 1
    ring
  -- the vertical coordinate
  have hnorm : ‖w‖ = outward top * w 2 * √(1 + σ ^ 2) := by
    have h3 : ‖w‖ ^ 2 = (outward top * w 2 * √(1 + σ ^ 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h1, ← hσ0]
      linear_combination (-(w 2) ^ 2 * (1 + σ ^ 2)) * ho
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg h2.le (Real.sqrt_nonneg _))).1 h3
  have hs : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hz : (√(m t ^ 2 + 1))⁻¹ * l t = w 2 := by
    have h3 : outward top * ((√(m t ^ 2 + 1))⁻¹ * l t) = outward top * w 2 := by
      refine mul_right_cancel₀ hs.ne' (Eq.trans ?_ (hFt.trans hnorm))
      simp only [F]
      ring
    have h4 : outward top ≠ 0 := left_ne_zero_of_mul_eq_one ho
    exact mul_left_cancel₀ h4 h3
  obtain ⟨h3, h4⟩ := abs_lt.1 hmt
  refine ⟨(1 / 2, (m t + 2) / 4, t), ⟨⟨by norm_num, ?_, ht'.1⟩, ⟨by norm_num, ?_, ht'.2⟩⟩, ?_⟩
  · show (0 : ℝ) ≤ (m t + 2) / 4
    linarith
  · show (m t + 2) / 4 ≤ (1 : ℝ)
    linarith
  ext i
  fin_cases i
  · show (boxLength (1 / 2, (m t + 2) / 4, t))⁻¹ * (k t * (4 * ((m t + 2) / 4) - 2)) = w 0
    rw [hG, ← hσ0, ← hz]
    simp only [m]
    field_simp
    ring
  · show (boxLength (1 / 2, (m t + 2) / 4, t))⁻¹ * (k t * (2 - 4 * (1 / 2))) = w 1
    rw [h1]
    ring
  · show (boxLength (1 / 2, (m t + 2) / 4, t))⁻¹ * l t = w 2
    rw [hG, hz]

end FurtherNotions.RelativeHandlebody

end
