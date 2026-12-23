/-
Values of holomorphic functions on the disc with given boundary values.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Values of a holomorphic function on the disc

A holomorphic function on the unit disc that is continuous on the closed disc and not constant
omits every unbounded connected set that it omits on the unit circle.  So a function with values on
the line `x + y = 0` over one half of the circle and in the quadrants `0 ≤ xy` over the other half
is zero.

## Main results

* `SymplecticKhovanov.notMem_of_isPreconnected`: the omitted sets.
* `SymplecticKhovanov.eq_zero_of_line_quadrants`: the function that is zero.
-/

open Set Metric Filter Topology

namespace SymplecticKhovanov

variable {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))

include hc hd

/-- A holomorphic function on the disc that is not constant has an open image. -/
theorem isOpen_image_ball (hf : ¬∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c) :
    IsOpen (f '' ball 0 1) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, h⟩ | h
  · have h' : EqOn f (fun _ => c) (ball 0 1) := h
    exact absurd ⟨c, h'.of_subset_closure hc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge⟩ hf
  · exact h _ subset_rfl isOpen_ball

/-- **Omitted sets.**  A holomorphic function on the disc that is not constant omits each unbounded
connected set that it omits on the circle. -/
theorem notMem_of_isPreconnected (hf : ¬∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c)
    {U : Set ℂ} (hU : IsPreconnected U) (hu : ¬Bornology.IsBounded U)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ U) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : f z ∉ U := by
  have hK : IsCompact (f '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hc
  intro hzU
  have hb : ∀ w ∈ closedBall (0 : ℂ) 1, f w ∈ U → f w ∈ f '' ball 0 1 := fun w hw hwU =>
    mem_image_of_mem f ((mem_closedBall.1 hw).lt_of_ne fun h => hs w h hwU)
  refine hu (hK.isBounded.subset ?_)
  by_contra hn
  obtain ⟨p, hpU, hp⟩ := not_subset.1 hn
  obtain ⟨q, hqU, hq₁, hq₂⟩ := hU _ _ (isOpen_image_ball hc hd hf) hK.isClosed.isOpen_compl
    (fun w _ => or_iff_not_imp_right.2 fun h => by
      obtain ⟨v, hv, rfl⟩ := not_not.1 h
      exact hb v hv ‹_›) ⟨f z, hzU, hb z hz hzU⟩ ⟨p, hpU, hp⟩
  exact hq₂ (image_mono ball_subset_closedBall hq₁)

/-- A holomorphic function on the disc that vanishes over half of the circle is zero. -/
theorem eq_zero_of_half_circle (h : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → f z = 0) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : f z = 0 := by
  have hm : MapsTo Neg.neg (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun w hw => by simpa using hw
  have hm' : MapsTo Neg.neg (ball (0 : ℂ) 1) (ball 0 1) := fun w hw => by simpa using hw
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hd' : DifferentiableOn ℂ (fun w => f (-w)) (ball 0 1) :=
    hd.comp (differentiableOn_neg _) hm'
  have h₀ : EqOn (fun w => f w * f (-w)) 0 (ball 0 1) :=
    Complex.eqOn_of_eqOn_frontier isBounded_ball ⟨hd.mul hd', hcl ▸ hc.mul
      (hc.comp continuousOn_neg hm)⟩ diffContOnCl_const (by
        rw [frontier_ball 0 one_ne_zero]
        intro w hw
        rcases le_total 0 w.re with hr | hr
        · exact (congrArg (· * _) (h w hw hr)).trans (zero_mul _)
        · exact (congrArg (_ * ·) (h (-w) (by simpa using hw) (by simpa using hr))).trans
            (mul_zero _))
  have h₁ : EqOn f 0 (ball 0 1) := by
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hd.analyticOnNhd isOpen_ball)
      (hd'.analyticOnNhd isOpen_ball) h₀ (convex_ball (0 : ℂ) 1).isPreconnected with h' | h'
    · exact h'
    · exact fun w hw => by simpa using h' (-w) (hm' hw)
  exact (h₁.of_subset_closure hc continuousOn_const ball_subset_closedBall hcl.ge) hz

/-- **A holomorphic function between a line and two quadrants is zero**: one whose values satisfy
`x + y = 0` over one half of the circle and `0 ≤ xy` over the other half. -/
theorem eq_zero_of_line_quadrants
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (f z).re + (f z).im = 0)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → 0 ≤ (f z).re * (f z).im) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : f z = 0 := by
  refine eq_zero_of_half_circle hc hd (fun w hw hr => ?_) hz
  have h₀ := hα w hw hr
  suffices h : 0 ≤ (f w).re * (f w).im by
    have h₁ : (f w).im = -(f w).re := by linarith
    rw [h₁] at h
    have h₂ : (f w).re = 0 := by nlinarith [sq_nonneg (f w).re]
    exact Complex.ext h₂ (by rw [h₁, h₂]; simp)
  by_cases hf : ∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c
  · obtain ⟨c, h⟩ := hf
    have h₁ := hβ (-1) (by simp) (by simp)
    rwa [h _ (by simp), ← h w (sphere_subset_closedBall hw)] at h₁
  have h₁ : ∀ z ∈ closedBall (0 : ℂ) 1, (f z).re + (f z).im = 0 ∨ 0 ≤ (f z).re * (f z).im := by
    intro z hz
    by_contra! hn
    have h0 : f z ≠ 0 := fun h => by simp [h] at hn
    refine notMem_of_isPreconnected hc hd hf (U := (fun r : ℝ => r • f z) '' Ici 1)
      (isPreconnected_Ici.image _ (by fun_prop)) ?_ ?_ hz ⟨1, self_mem_Ici, one_smul _ _⟩
    · rintro hb
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      have h1 := hC _ (mem_image_of_mem _ (le_max_left (1 : ℝ) ((C + 1) / ‖f z‖)))
      have h2 := norm_pos_iff.2 h0
      have h3 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((C + 1) / ‖f z‖)) h2.le
      rw [div_mul_cancel₀ _ h2.ne'] at h3
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
      linarith
    · rintro v hv ⟨r, hr, h⟩
      have hr' : 0 < r := zero_lt_one.trans_le hr
      have h1 : (f v).re = r * (f z).re := by rw [← h]; simp
      have h2 : (f v).im = r * (f z).im := by rw [← h]; simp
      rcases le_total 0 v.re with h' | h'
      · have := hα v hv h'
        rw [h1, h2, ← mul_add] at this
        exact hn.1 ((mul_eq_zero.1 this).resolve_left hr'.ne')
      · have := hβ v hv h'
        rw [h1, h2] at this
        nlinarith [mul_pos hr' hr']
  have h₂ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (f z).re * (f z).im := by
    intro z hz
    by_contra! hn
    have h3 := (h₁ z (ball_subset_closedBall hz)).resolve_right hn.not_ge
    have h4 : Tendsto (fun ε : ℝ => f z + ε) (𝓝 0) (𝓝 (f z)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h5 : ∀ᶠ p in 𝓝 (f z), p ∈ f '' ball 0 1 ∧ p.re * p.im < 0 :=
      ((isOpen_image_ball hc hd hf).eventually_mem (mem_image_of_mem f hz)).and
        ((Complex.continuous_re.mul Complex.continuous_im).continuousAt.eventually_lt
          continuousAt_const hn)
    obtain ⟨ε, ⟨⟨v, hv, hv'⟩, hε⟩, hε'⟩ :=
      ((h4.eventually h5).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin :
        ∀ᶠ ε in 𝓝[≠] (0 : ℝ), _ ∧ ε ∈ ({0}ᶜ : Set ℝ)).exists
    rw [← hv'] at hε
    have h6 := (h₁ v (ball_subset_closedBall hv)).resolve_right hε.not_ge
    rw [hv'] at h6
    simp at h6
    exact hε' (by simp; linarith)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h₃ : IsClosed {p : ℂ | 0 ≤ p.re * p.im} :=
    isClosed_le continuous_const (Complex.continuous_re.mul Complex.continuous_im)
  have h₄ : MapsTo f (ball 0 1) {p : ℂ | 0 ≤ p.re * p.im} := h₂
  have h₅ := h₄.closure_of_continuousOn (hcl ▸ hc) (hcl ▸ sphere_subset_closedBall hw)
  rwa [h₃.closure_eq] at h₅

end SymplecticKhovanov
