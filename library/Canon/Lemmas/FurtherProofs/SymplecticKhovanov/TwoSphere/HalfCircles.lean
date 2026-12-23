/-
Holomorphic maps of the disc with boundary values on two half circles.
-/
import Canon.Lemmas.HeegaardFloer.BigonUnique

/-!
# Maps of the disc with boundary values on half circles

A holomorphic function on the unit disc of modulus one on the circle maps the right half of the
circle to the lower half and the left half to the upper half.  Then it is constant, or a rotation of
a translation of the strip, from `-1` to `1`.

## Main results

* `SeidelSmith.MapsHalfCircles`: the boundary conditions.
* `SeidelSmith.MapsHalfCircles.eq_of_eq`, `SeidelSmith.MapsHalfCircles.not_reversed`,
  `SeidelSmith.MapsHalfCircles.exists_eq_diskTranslationFun`: the three cases.
-/

open Complex HeegaardFloer HeegaardFloer.ModelDisk Metric Set
open scoped Real Topology

namespace SeidelSmith

/-- A point of the upper half of the unit circle. -/
theorem exp_arccos_mul_I {w : ℂ} (h : ‖w‖ = 1) (hw : 0 ≤ w.im) :
    exp ((Real.arccos w.re : ℝ) * I) = w := by
  have h1 := abs_le.1 ((abs_re_le_norm w).trans h.le)
  have h2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← one_pow 2, ← h, ← normSq_eq_norm_sq, normSq_apply]
    ring
  refine Complex.ext ?_ ?_
  · rw [exp_ofReal_mul_I_re, Real.cos_arccos h1.1 h1.2]
  · rw [exp_ofReal_mul_I_im, Real.sin_arccos, show 1 - w.re ^ 2 = w.im ^ 2 by linarith,
      Real.sqrt_sq hw]

/-- A point of the lower half of the unit circle. -/
theorem exp_neg_arccos_mul_I {w : ℂ} (h : ‖w‖ = 1) (hw : w.im ≤ 0) :
    exp ((-Real.arccos w.re : ℝ) * I) = w := by
  have h1 := exp_arccos_mul_I (w := starRingEnd ℂ w) (by rwa [RCLike.norm_conj])
    (by rw [conj_im]; linarith)
  rw [conj_re] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, conj_conj] at h2
  rwa [ofReal_neg, neg_mul, ← mul_neg]

/-- The function `f` on the closed disc is holomorphic inside and maps the right half of the unit
circle to its lower half and the left half to the upper half. -/
structure MapsHalfCircles (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  norm_eq : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1
  im_nonpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im ≤ 0
  im_nonneg : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ (f z).im

namespace MapsHalfCircles

variable {f : ℂ → ℂ} (h : MapsHalfCircles f)
include h

/-- The number of turns along the circle. -/
theorem hasWinding {n : ℤ} (hn : Real.arccos (f (-I)).re - Real.arccos (f I).re = π * n) :
    HasWinding f n := by
  have hc : Continuous fun t : ℝ => (f (exp (t * I))).re :=
    continuous_re.comp ((h.continuousOn.mono sphere_subset_closedBall).comp_continuous
      (by fun_prop) fun t => by simp [norm_exp_ofReal_mul_I])
  refine ⟨fun t => -Real.arccos (f (exp (t * I))).re, fun t => Real.arccos (f (exp (t * I))).re,
    (Real.continuous_arccos.comp hc).neg.continuousOn,
    (Real.continuous_arccos.comp hc).continuousOn,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h1 := norm_exp_ofReal_mul_I t
    rw [h.norm_eq _ h1, ofReal_one, div_one]
    refine exp_neg_arccos_mul_I (h.norm_eq _ h1) (h.im_nonpos _ h1 ?_)
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  · have h1 := norm_exp_ofReal_mul_I t
    rw [h.norm_eq _ h1, ofReal_one, div_one]
    refine exp_arccos_mul_I (h.norm_eq _ h1) (h.im_nonneg _ h1 ?_)
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  · simp only [exp_pi_div_two_mul_I', ModelDisk.exp_neg_pi_div_two_mul_I,
      exp_three_pi_div_two_mul_I]
    linarith

/-- A function with equal values at the ends is constant. -/
theorem eq_of_eq (he : f (-I) = f I) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : f z = f I := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h0 := (h.hasWinding (n := 0) (by simp [he])).forall_ne_zero_of_zero h.continuousOn
    h.differentiableOn
  have hd : DiffContOnCl ℂ f (ball 0 1) := ⟨h.differentiableOn, hcl ▸ h.continuousOn⟩
  have hle : ∀ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 1) → (∀ w : ℂ, ‖w‖ = 1 → ‖g w‖ = 1) →
      ∀ w ∈ closedBall (0 : ℂ) 1, ‖g w‖ ≤ 1 := fun g hg hg1 w hw =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg (fun w hw => by
      rw [frontier_ball _ one_ne_zero] at hw
      exact (hg1 w (by simpa using hw)).le) (hcl ▸ hw)
  have h1 := hle f hd h.norm_eq
  have h2 := hle (fun w => (f w)⁻¹) (hd.inv fun w hw => h0 w (hcl ▸ hw)) fun w hw => by
    rw [norm_inv, h.norm_eq w hw, inv_one]
  have h3 : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f w‖ = 1 := fun w hw => by
    refine (h1 w hw).antisymm ?_
    have h4 := h2 w hw
    rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 (h0 w hw))] at h4
  have h4 := eqOn_closure_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hd (mem_ball_self one_pos) fun w hw => by
      simp [h3 w (ball_subset_closedBall hw), h3 0 (by simp)]
  rw [hcl] at h4
  exact (h4 hz).trans (h4 (show I ∈ closedBall (0 : ℂ) 1 by simp)).symm

/-- No such function leads from `1` to `-1`. -/
theorem not_reversed (hm : f (-I) = 1) (hp : f I = -1) : False := by
  have := (h.hasWinding (n := -1) (by simp [hm, hp])).nonneg h.continuousOn h.differentiableOn
  omega

/-- **The functions from `-1` to `1`** are translations of the strip, turned by a right angle. -/
theorem exists_eq_diskTranslationFun (hm : f (-I) = -1) (hp : f I = 1) :
    ∃ t : ℝ, |t| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z = -I * diskTranslationFun t z := by
  obtain ⟨a, c, ha, -, hf⟩ := (h.hasWinding (n := 1) (by simp [hm, hp])).exists_eq_blaschke
    h.continuousOn h.differentiableOn h.norm_eq
  obtain ⟨t, ht, h1⟩ := ModelDisk.exists_eq_diskTranslationFun (c := I * c) ha
    (by rw [mul_assoc, ← hf I (by simp), hp, mul_one])
    (by rw [mul_assoc, ← hf (-I) (by simp), hm]; ring)
  refine ⟨t, ht, fun z hz => ?_⟩
  rw [← h1, hf z hz]
  linear_combination (c * blaschke a z) * I_mul_I

/-- The values lie in the disc. -/
theorem norm_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖f z‖ ≤ 1 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨h.differentiableOn, hcl ▸ h.continuousOn⟩ (fun w hw => ?_) (hcl ▸ hz)
  rw [frontier_ball _ one_ne_zero] at hw
  exact (h.norm_eq w (by simpa using hw)).le

/-- The values at the ends are real. -/
theorem apply_I_eq {z : ℂ} (hz : ‖z‖ = 1) (h0 : z.re = 0) : f z = 1 ∨ f z = -1 := by
  have h1 : (f z).im = 0 := le_antisymm (h.im_nonpos z hz h0.ge) (h.im_nonneg z hz h0.le)
  have h2 := h.norm_eq z hz
  have h3 : f z = ((f z).re : ℝ) := Complex.ext rfl (by simpa using h1)
  rw [h3, norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h2
  rw [h3]
  exact_mod_cast h2

end MapsHalfCircles

/-! ### Two factors -/

/-- Points of the disc are at least as far from `1 + ε` as from `1`. -/
theorem norm_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖1 - w‖ ≤ ‖1 + ε - w‖ := by
  have h1 := (re_le_norm w).trans hw
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im]
  nlinarith

variable {f g F G : ℂ → ℂ}

/-- A function is bounded by another one `1 - f ^ 2` on the disc if it is on the circle. -/
theorem norm_sq_le (hf : ContinuousOn f (closedBall 0 1)) (hf' : DifferentiableOn ℂ f (ball 0 1))
    (hF : ContinuousOn F (closedBall 0 1)) (hF' : DifferentiableOn ℂ F (ball 0 1))
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ ^ 2 ≤ ‖1 - f z ^ 2‖)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖F z‖ ^ 2 ≤ ‖1 - f z ^ 2‖ := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h2 : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f w ^ 2‖ ≤ 1 := fun w hw => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hle w hw)
  have key : ∀ ε : ℝ, 0 < ε → ‖F z‖ ^ 2 ≤ ‖1 + ε - f z ^ 2‖ := fun ε hε => by
    have hne : ∀ w ∈ closedBall (0 : ℂ) 1, 1 + ε - f w ^ 2 ≠ 0 := fun w hw h0 => by
      have h3 : ((1 + ε : ℝ) : ℂ) = f w ^ 2 := by
        push_cast
        linear_combination h0
      have h4 := h2 w hw
      rw [← h3, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h4
      linarith
    have h3 := norm_le_of_forall_mem_frontier_norm_le (f := fun w => F w ^ 2 / (1 + ε - f w ^ 2))
      (C := 1) isBounded_ball ⟨(hF'.pow 2).div ((differentiableOn_const _).sub (hf'.pow 2))
        fun w hw => hne w (ball_subset_closedBall hw), hcl ▸ (hF.pow 2).div
        (continuousOn_const.sub (hf.pow 2)) hne⟩ (fun w hw => ?_) (hcl ▸ hz)
    · rwa [norm_div, norm_pow, div_le_one (norm_pos_iff.2 (hne z hz))] at h3
    · rw [frontier_ball _ one_ne_zero] at hw
      have hw' := sphere_subset_closedBall hw
      rw [norm_div, norm_pow, div_le_one (norm_pos_iff.2 (hne w hw'))]
      exact (h w (by simpa using hw)).trans (norm_one_sub_le (h2 w hw') hε.le)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε : ℝ => ‖1 + ε - f z ^ 2‖) ?_
    (eventually_mem_nhdsWithin.mono key)
  have h3 : Continuous fun ε : ℝ => ‖1 + ε - f z ^ 2‖ := by fun_prop
  simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Two factors of `1 - f ^ 2`** with equal moduli on the circle have equal moduli on the disc. -/
theorem norm_sq_eq (hf : ContinuousOn f (closedBall 0 1)) (hf' : DifferentiableOn ℂ f (ball 0 1))
    (hF : ContinuousOn F (closedBall 0 1)) (hF' : DifferentiableOn ℂ F (ball 0 1))
    (hG : ContinuousOn G (closedBall 0 1)) (hG' : DifferentiableOn ℂ G (ball 0 1))
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, F z * G z = 1 - f z ^ 2)
    (hFG : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = ‖G z‖)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖F z‖ ^ 2 = ‖1 - f z ^ 2‖ := by
  have h1 := norm_sq_le hf hf' hF hF' hle (fun w hw => by
    rw [← h w (by simp [hw]), norm_mul, ← hFG w hw, sq]) hz
  have h2 := norm_sq_le hf hf' hG hG' hle (fun w hw => by
    rw [← h w (by simp [hw]), norm_mul, hFG w hw, sq]) hz
  refine h1.antisymm ?_
  have h3 : ‖F z‖ * ‖G z‖ = ‖1 - f z ^ 2‖ := by rw [← norm_mul, h z hz]
  rcases (norm_nonneg (G z)).eq_or_lt with h0 | h0
  · rw [← h3, ← h0, mul_zero]
    positivity
  · rw [← h3] at h2 ⊢
    have h4 : ‖G z‖ ≤ ‖F z‖ := by nlinarith
    nlinarith [norm_nonneg (F z)]

/-- Holomorphic functions with equal moduli and one common value are equal. -/
theorem eqOn_of_norm_eq (hF : ContinuousOn F (closedBall 0 1))
    (hF' : DifferentiableOn ℂ F (ball 0 1))
    (hG : ContinuousOn G (closedBall 0 1)) (hG' : DifferentiableOn ℂ G (ball 0 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ = ‖G z‖) (h0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0)
    (h1 : F 0 = G 0) : EqOn F G (closedBall 0 1) := by
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖F z / G z‖ = 1 := fun z hz => by
    rw [norm_div, h z hz, div_self (norm_ne_zero_iff.2 (h0 z hz))]
  have h3 := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hF'.div hG' h0) (mem_ball_self one_pos) fun z hz =>
      ((h2 z hz).trans (h2 0 (mem_ball_self one_pos)).symm).le
  have h4 : EqOn F G (ball 0 1) := fun z hz => by
    have h5 := h3 hz
    rw [Function.const_apply, Pi.div_apply, Pi.div_apply, h1,
      div_self (h0 0 (mem_ball_self one_pos))] at h5
    exact (div_eq_one_iff_eq (h0 z hz)).1 h5
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  exact h4.of_subset_closure hF hG ball_subset_closedBall hcl.ge

end SeidelSmith
