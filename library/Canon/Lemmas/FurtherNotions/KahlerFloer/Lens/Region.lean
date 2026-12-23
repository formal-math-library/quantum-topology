/-
The values of holomorphic discs between two circles of the plane.
-/
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Discs between two circles

The circles with the centres `-1` and `1` through `i` and `-i` bound a lens.  A holomorphic function
on the disc that omits `-2` and `2`, and whose values on the two halves of the unit circle lie on
the two circles, has its values in the lens.

## Main results

* `FurtherNotions.KahlerFloer.Lens.notMem_of_isPreconnected`: values that cannot be taken.
* `FurtherNotions.KahlerFloer.Lens.power_nonpos`: the values lie in the lens.
-/

open Set Metric

namespace FurtherNotions.KahlerFloer.Lens

/-! ### Omitted values -/

section Omitted

variable {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
include hc

/-- A function that is constant inside the disc is constant on the disc. -/
theorem eqOn_const {w : ℂ} (hw : ∀ z ∈ ball (0 : ℂ) 1, f z = w) :
    EqOn f (fun _ => w) (closedBall 0 1) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
  exact Set.EqOn.of_subset_closure hw hc continuousOn_const subset_closure subset_rfl

include hd

/-- A function on the disc that is holomorphic inside has no value in a connected set that contains
an omitted value and no value of the unit circle. -/
theorem notMem_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ S) {p : ℂ} (hp : p ∈ S)
    (hp' : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ p) : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ S := by
  intro z hz hzS
  have hz' : z ∈ ball (0 : ℂ) 1 := by
    by_contra h
    exact hs z (mem_sphere.2 (le_antisymm hz (not_lt.1 h))) hzS
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
  · have h1 := eqOn_const hc hw
    refine hs 1 (by simp) ?_
    rw [h1 (by simp : (1 : ℂ) ∈ closedBall 0 1), ← h1 hz]
    exact hzS
  · have hcov : S ⊆ f '' ball 0 1 ∪ (f '' closedBall 0 1)ᶜ := fun y hy => by
      by_cases hy' : y ∈ f '' closedBall 0 1
      · obtain ⟨b, hb, rfl⟩ := hy'
        refine .inl (mem_image_of_mem f ?_)
        by_contra h
        exact hs b (mem_sphere.2 (le_antisymm hb (not_lt.1 h))) hy
      · exact .inr hy'
    obtain ⟨y, -, ⟨a, ha, rfl⟩, hy⟩ := hS _ _ (h _ subset_rfl isOpen_ball)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed.isOpen_compl hcov
      ⟨f z, hzS, mem_image_of_mem f hz'⟩ ⟨p, hp, fun ⟨b, hb, h⟩ => hp' b hb h⟩
    exact hy (mem_image_of_mem f (ball_subset_closedBall ha))

end Omitted

/-! ### The lens -/

/-- The power of the point `w` for the circle with the centre `σ`, where `σ` is `1` or `-1`: it is
negative inside. -/
def power (σ : ℝ) (w : ℂ) : ℝ := (w.re - σ) ^ 2 + w.im ^ 2 - 2

theorem continuous_power (σ : ℝ) : Continuous (power σ) := by
  unfold power
  fun_prop

/-- Inside one circle and outside the other a segment to the centre of the puncture stays there. -/
theorem power_of_mem_segment {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w v : ℂ} (h₁ : power σ w < 0)
    (h₂ : 0 < power (-σ) w) (hv : v ∈ segment ℝ w (2 * σ)) : power σ v < 0 ∧ 0 < power (-σ) v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  obtain rfl : b = 1 - a := by linarith
  have key : ∀ x y : ℝ, (x - 1) ^ 2 + y ^ 2 < 2 → 2 < (x + 1) ^ 2 + y ^ 2 →
      (a * x + (1 - a) * 2 - 1) ^ 2 + (a * y) ^ 2 < 2 ∧
        2 < (a * x + (1 - a) * 2 + 1) ^ 2 + (a * y) ^ 2 := fun x y h₁ h₂ => by
    constructor
    · nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb)
        (add_nonneg (sq_nonneg (x - 2)) (sq_nonneg y))]
    · rcases le_total 1 x with h | h
      · nlinarith [mul_nonneg ha (sub_nonneg.2 h), sq_nonneg (a * (x - 2)), sq_nonneg (a * y)]
      · nlinarith [mul_nonneg hb (sub_nonneg.2 h), mul_nonneg (mul_nonneg hb ha) (sub_nonneg.2 h),
          mul_nonneg hb (sub_nonneg.2 h₁.le), mul_nonneg (mul_nonneg hb ha) (sub_nonneg.2 h₁.le)]
  simp only [power, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    at h₁ h₂ ⊢
  rcases hσ with rfl | rfl
  · have := key w.re w.im (by linarith) (by linarith)
    constructor <;> nlinarith
  · have := key (-w.re) w.im (by linarith) (by linarith)
    constructor <;> nlinarith

/-- Outside both circles the points beyond stay there. -/
theorem power_smul {σ : ℝ} {w : ℂ} (h : 0 < power σ w) (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 1 ≤ t) :
    0 < power σ (t • w) := by
  simp only [power, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (add_nonneg (sq_nonneg w.re) (sq_nonneg w.im)),
    mul_nonneg (zero_le_one.trans ht) (mul_nonneg (sub_nonneg.2 ht)
      (add_nonneg (sq_nonneg w.re) (sq_nonneg w.im))), mul_pos (zero_lt_one.trans_le ht) h]

/-- The points on a circle are limits of points inside. -/
theorem mem_closure_of_power_eq_zero {σ : ℝ} {w : ℂ} (h : power σ w = 0) :
    w ∈ closure {v | power σ v < 0} := by
  have hb : ball (σ : ℂ) √2 ⊆ {v | power σ v < 0} := fun v hv => by
    have h1 := pow_lt_pow_left₀ (mem_ball_iff_norm.1 hv) (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt zero_le_two] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h1
    show (v.re - σ) ^ 2 + v.im ^ 2 - 2 < 0
    linarith
  refine closure_mono hb ?_
  rw [closure_ball _ (by positivity), mem_closedBall_iff_norm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [power] at h
  linarith

/-- **The values of a holomorphic disc between the two circles lie in the lens**, if it omits the
two punctures. -/
theorem power_nonpos {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h2 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 2 ∧ f z ≠ -2)
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → power (-1) (f z) = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → power 1 (f z) = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, power 1 (f z) ≤ 0 ∧ power (-1) (f z) ≤ 0 := by
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, power 1 (f z) = 0 ∨ power (-1) (f z) = 0 := fun z hz =>
    (le_total 0 z.re).elim (fun h => .inr (hα z (by simpa using hz) h))
      fun h => .inl (hβ z (by simpa using hz) h)
  have h1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z ∈ closedBall (0 : ℂ) 1,
      ¬ (power σ (f z) < 0 ∧ 0 < power (-σ) (f z)) := by
    rintro σ hσ z hz ⟨h3, h4⟩
    refine notMem_of_isPreconnected hc hd (convex_segment (f z) (2 * σ : ℂ)).isPreconnected
      (fun y hy h => ?_) (right_mem_segment ℝ _ _) (fun y hy => ?_) z hz (left_mem_segment ℝ _ _)
    · have h5 := power_of_mem_segment hσ h3 h4 h
      rcases hσ with rfl | rfl
      · rcases hs y hy with h6 | h6 <;> simp [h6] at h5
      · rw [neg_neg] at h5
        rcases hs y hy with h6 | h6 <;> simp [h6] at h5
    · rcases hσ with rfl | rfl
      · simpa using (h2 y hy).1
      · simpa using (h2 y hy).2
  have h3 : ∀ z ∈ closedBall (0 : ℂ) 1, ¬ (0 < power 1 (f z) ∧ 0 < power (-1) (f z)) := by
    rintro z hz ⟨h3, h4⟩
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isBounded.exists_norm_le
    have h5 : 0 < ‖f z‖ := norm_pos_iff.2 fun h => by simp [h, power] at h3
    have h6 : 1 ≤ max 1 ((C + 1) / ‖f z‖) := le_max_left _ _
    refine notMem_of_isPreconnected hc hd (S := (fun t : ℝ => t • f z) '' Ici 1)
      (isPreconnected_Ici.image _ (by fun_prop)) ?_ (mem_image_of_mem _ h6) (fun y hy h => ?_) z hz
      ⟨1, self_mem_Ici, one_smul _ _⟩
    · rintro y hy ⟨t, ht, h⟩
      have h7 := power_smul h3 (by norm_num) (mem_Ici.1 ht)
      have h8 := power_smul h4 (by norm_num) (mem_Ici.1 ht)
      rcases hs y hy with h9 | h9 <;> rw [← h] at h9 <;> simp_all
    · have h7 := hC _ (mem_image_of_mem f hy)
      rw [h, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h6)] at h7
      have h8 := (div_le_iff₀ h5).1 (le_max_right 1 ((C + 1) / ‖f z‖))
      linarith
  have h4 : ∀ z ∈ ball (0 : ℂ) 1, power 1 (f z) ≤ 0 ∧ power (-1) (f z) ≤ 0 := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
    · have h5 := eqOn_const hc hw
      intro z hz
      rw [h5 (ball_subset_closedBall hz)]
      have h6 := hα 1 (by simp) (by simp)
      have h7 := hβ (-1) (by simp) (by simp)
      rw [h5 (by simp : (1 : ℂ) ∈ closedBall 0 1)] at h6
      rw [h5 (by simp : (-1 : ℂ) ∈ closedBall 0 1)] at h7
      exact ⟨h7.le, h6.le⟩
    · have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z ∈ ball (0 : ℂ) 1,
          ¬ (power σ (f z) = 0 ∧ 0 < power (-σ) (f z)) := by
        rintro σ hσ z hz ⟨h5, h6⟩
        obtain ⟨y, ⟨a, ha, rfl⟩, h7, h8⟩ := mem_closure_iff.1 ((isOpen_lt continuous_const
          (continuous_power (-σ))).inter_closure ⟨h6, mem_closure_of_power_eq_zero h5⟩) _
          (h _ subset_rfl isOpen_ball) (mem_image_of_mem f hz)
        exact h1 σ hσ a (ball_subset_closedBall ha) ⟨h8, h7⟩
      intro z hz
      have h5 := key 1 (.inl rfl) z hz
      have h6 := key (-1) (.inr rfl) z hz
      have h7 := h1 1 (.inl rfl) z (ball_subset_closedBall hz)
      have h8 := h1 (-1) (.inr rfl) z (ball_subset_closedBall hz)
      have h9 := h3 z (ball_subset_closedBall hz)
      rw [neg_neg] at h6 h8
      constructor
      · by_contra! h
        rcases lt_trichotomy (power (-1) (f z)) 0 with h' | h' | h' <;> simp_all
      · by_contra! h
        rcases lt_trichotomy (power 1 (f z)) 0 with h' | h' | h' <;> simp_all
  have h5 : IsClosed {w | power 1 w ≤ 0 ∧ power (-1) w ≤ 0} :=
    (isClosed_le (continuous_power 1) continuous_const).inter
      (isClosed_le (continuous_power (-1)) continuous_const)
  intro z hz
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc hz
  exact h5.closure_subset_iff.2 (image_subset_iff.2 h4) (hc.image_closure (mem_image_of_mem f hz))

end FurtherNotions.KahlerFloer.Lens
