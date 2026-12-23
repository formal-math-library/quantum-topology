/-
A conformal map of the disk onto a rectangle, with its corners, its smoothness up to the sides and
its uniqueness.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BorderedFloer.ConformalRectangle
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# The conformal rectangle

The rectangle with the corners `2`, `2 - i`, `-i` and `0` is the image of the closed disk under a
homeomorphism that is holomorphic inside and carries `-1`, `i` and `-i` to the first three corners.
By the reflection principle it is smooth up to the open sides.  It is the only holomorphic map with
these three values that carries the arcs between them to the lines through the sides.

## Main results

* `Published2.WhitneyPolygon.contDiffWithinAt_of_line`: smoothness where the circle goes to a line.
* `Published2.WhitneyPolygon.exists_conformalRectangle`: the conformal map.
* `Published2.WhitneyPolygon.eqOn_conformalRectangle`: its uniqueness.
-/

open Complex Metric Set Filter Topology

open FloerAnalysis FloerAnalysis.NICE HeegaardFloer.ModelDisk

open scoped Real ContDiff

noncomputable section

namespace Published2.WhitneyPolygon

/-- A map of the closed disk that is holomorphic inside and carries the circle near a point into a
line is smooth up to the circle there. -/
theorem contDiffWithinAt_of_line {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1))
    (hd : DifferentiableOn ℂ F (ball 0 1)) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {a : ℂ} (ha : a ≠ 0) {b : ℝ}
    (hline : ∀ᶠ z in 𝓝 z₀, ‖z‖ = 1 → (a * F z).im = b) :
    ContDiffWithinAt ℝ ∞ F (closedBall 0 1) z₀ := by
  have h0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz₀]; exact one_ne_zero)
  -- a half-plane coordinate near the point
  set e : ℂ → ℂ := fun w => z₀ * exp (I * w) with he
  have hen (w : ℂ) : ‖e w‖ = Real.exp (-w.im) := by
    rw [he, norm_mul, hz₀, one_mul, norm_exp]
    simp
  have hec : Continuous e := by fun_prop
  have he0 : e 0 = z₀ := by simp [he]
  obtain ⟨r, hr, hrl⟩ := Metric.eventually_nhds_iff_ball.1
    ((hec.tendsto 0).eventually (he0.symm ▸ hline))
  obtain ⟨G, hG, hGe, -⟩ := RealLineReflection.exists_symmetric_extension
    (f := fun w => a * F (e w) - b * I) (U := ball 0 r) isOpen_ball (fun z hz => by simpa using hz)
    (((continuousOn_const.mul (hc.comp hec.continuousOn fun w hw => by
      rw [mem_closedBall_zero_iff, hen]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 hw.2))).sub continuousOn_const))
    (fun z hz him => by
      have hb : e z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hen]
        exact Real.exp_lt_one_iff.2 (neg_neg_of_pos him)
      have h1 : DifferentiableAt ℂ F (e z) := (hd _ hb).differentiableAt (isOpen_ball.mem_nhds hb)
      have h2 : DifferentiableAt ℂ e z := by fun_prop
      exact ((h1.comp z h2).const_mul a).sub_const _)
    (fun z hz him => by
      have := hrl z hz (by rw [hen, him]; simp)
      simp [this])
  -- back to the disk
  set l : ℂ → ℂ := fun z => -I * log (z / z₀) with hl
  have hl0 : l z₀ = 0 := by simp [hl, div_self h0]
  have hla : AnalyticAt ℂ l z₀ := by
    refine analyticAt_const.mul (AnalyticAt.clog (analyticAt_id.div analyticAt_const h0) ?_)
    simp [div_self h0]
  have hGa : AnalyticAt ℂ (fun z => (G (l z) + b * I) / a) z₀ := by
    have h1 : AnalyticAt ℂ G (l z₀) :=
      hG.analyticAt (isOpen_ball.mem_nhds (by rw [hl0]; exact mem_ball_self hr))
    exact ((h1.comp hla).add analyticAt_const).div analyticAt_const ha
  have hev : ∀ᶠ z in 𝓝 z₀, z ≠ 0 ∧ l z ∈ ball (0 : ℂ) r :=
    (isOpen_ne.eventually_mem h0).and (hla.continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hl0]; exact mem_ball_self hr)))
  have hF : ∀ z, z ≠ 0 ∧ l z ∈ ball (0 : ℂ) r → z ∈ closedBall (0 : ℂ) 1 →
      F z = (G (l z) + b * I) / a := by
    rintro z ⟨hz, hzr⟩ hzb
    have h1 : e (l z) = z := by
      simp only [he, hl]
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_log (div_ne_zero hz h0),
        mul_div_cancel₀ _ h0]
    have h2 : 0 ≤ (l z).im := by
      have h3 := hen (l z)
      rw [h1] at h3
      have h4 := mem_closedBall_zero_iff.1 hzb
      rw [h3, Real.exp_le_one_iff] at h4
      linarith
    rw [hGe ⟨hzr, h2⟩]
    beta_reduce
    rw [h1, sub_add_cancel, mul_div_cancel_left₀ _ ha]
  refine ((hGa.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ).contDiffWithinAt
    |>.congr_of_eventuallyEq ?_ (hF z₀ hev.self_of_nhds (mem_closedBall_zero_iff.2 hz₀.le))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with z hz hz' using hF z hz' hz

/-- An injective path in two closed sets with one common point, from the one set to the other, is in
the first set up to this point and in the second from it on. -/
theorem mem_of_le_of_injOn {g : ℝ → ℂ} {a b τ : ℝ} (hg : ContinuousOn g (Icc a b))
    (hi : InjOn g (Icc a b)) {C D : Set ℂ} (hC : IsClosed C) (hD : IsClosed D)
    (hCD : ∀ t ∈ Icc a b, g t ∈ C ∪ D) (hcap : C ∩ D ⊆ {g τ}) (hτ : τ ∈ Icc a b) (ha : g a ∈ C)
    (hb : g b ∈ D) {t : ℝ} (ht : t ∈ Icc a b) : (t ≤ τ → g t ∈ C) ∧ (τ ≤ t → g t ∈ D) := by
  have key {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (hsr : s ≤ r) (h1 : g s ∈ C)
      (h2 : g r ∈ D) : τ ∈ Icc s r ∧ g τ ∈ C ∩ D := by
    have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 hr.2
    obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image g (hg.mono hsub)) C D hC hD
      (by rintro _ ⟨q, hq, rfl⟩; exact hCD q (hsub hq))
      ⟨_, mem_image_of_mem g (left_mem_Icc.2 hsr), h1⟩
      ⟨_, mem_image_of_mem g (right_mem_Icc.2 hsr), h2⟩
    have e := hi (hsub hq) hτ (hcap hq')
    exact e ▸ ⟨hq, hq'⟩
  have hab := ht.1.trans ht.2
  have hmid := (key (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab ha hb).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hCD t ht with h' | h'
    · exact h'
    · obtain rfl := le_antisymm h (key (left_mem_Icc.2 hab) ht ht.1 ha h').1.2
      exact hmid.1
  · rcases hCD t ht with h' | h'
    · obtain rfl := le_antisymm h (key ht (right_mem_Icc.2 hab) ht.2 h' hb).1.1
      exact hmid.2
    · exact h'

/-- A conformal map of the disk onto the rectangle with the corners `2`, `2 - i`, `-i` and `0` that
carries `-1`, `i` and `-i` to the first three of them, and the point of angle `θ` to the fourth. -/
theorem exists_conformalRectangle : ∃ (F : ℂ → ℂ) (θ : ℝ), θ ∈ Ioo (-π) (-(π / 2)) ∧
    ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧ DifferentiableOn ℂ F (ball 0 1) ∧
    F '' ball 0 1 = Ioo 0 2 ×ℂ Ioo (-1) 0 ∧
    (∀ t ∈ Icc (π / 2) π, (F (exp (t * I))).re = 2) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2), (F (exp (t * I))).im = -1) ∧
    (∀ t ∈ Icc θ (-(π / 2)), (F (exp (t * I))).re = 0) ∧
    ∀ t ∈ Icc (-π) θ, (F (exp (t * I))).im = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨Φ, v, hc, hi, hd, him, -, hlow, hup, h1, h2, h3, hv, hvn, hvre, hvim, -⟩ :=
    BorderedFloer.ConformalRectangle.exists_conformal
  have hn (t : ℝ) : exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  set g : ℝ → ℂ := fun t => Φ (exp (t * I)) with hg
  have hgc : ContinuousOn g (Icc 0 π) := hc.comp (by fun_prop) fun t _ => hn t
  have hgi : InjOn g (Icc 0 π) := fun s hs t ht e => by
    have e' := congrArg Complex.re (hi (mem_closedBall_zero_iff.1 (hn s))
      (mem_closedBall_zero_iff.1 (hn t)) e)
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at e'
    exact Real.injOn_cos hs ht e'
  have hU (t : ℝ) (ht : t ∈ Icc 0 π) : (g t).re = 2 * π ∨ (g t).im = 0 ∨ (g t).re = 0 :=
    hup _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_im]; exact Real.sin_nonneg_of_mem_Icc ht)
  have g0 : g 0 = 2 * π - π * I := by simp [hg, h1]
  have gπ : g π = -(π * I) := by simp [hg, h2]
  have gm : g (π / 2) = 2 * π := by
    simp only [hg, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, h3]
  -- the angle of the fourth corner
  have hvt : g (arg v) = 0 := by
    have := norm_mul_exp_arg_mul_I v
    rw [hvn, ofReal_one, one_mul] at this
    simp only [hg, this, hv]
  have hva : arg v ∈ Ioo (π / 2) π := by
    refine ⟨?_, (arg_le_pi v).lt_of_ne fun h => hvim.ne' (arg_eq_pi_iff.1 h).2⟩
    have := abs_arg_le_pi_div_two_iff.not.2 (not_le.2 hvre)
    rw [abs_of_nonneg (arg_nonneg_iff.2 hvim.le)] at this
    exact not_le.1 this
  have k1 {t : ℝ} (ht : t ∈ Icc 0 π) := mem_of_le_of_injOn hgc hgi (τ := π / 2)
    (C := {w | w.re = 2 * π}) (D := {w | w.im = 0 ∨ w.re = 0})
    (isClosed_eq continuous_re continuous_const)
    ((isClosed_eq continuous_im continuous_const).union
      (isClosed_eq continuous_re continuous_const))
    (fun t ht => hU t ht) (fun w hw => by
      rw [mem_singleton_iff, gm]
      rcases hw.2 with h | h
      · exact Complex.ext (by simpa using hw.1) (by simpa using h)
      · exact absurd (hw.1.symm.trans h) (by positivity))
    ⟨by linarith, by linarith⟩ (by simp [g0]) (by simp [gπ]) ht
  have k2 {t : ℝ} (ht : t ∈ Icc 0 π) := mem_of_le_of_injOn hgc hgi (τ := arg v)
    (C := {w | w.re = 2 * π ∨ w.im = 0}) (D := {w | w.re = 0})
    ((isClosed_eq continuous_re continuous_const).union
      (isClosed_eq continuous_im continuous_const))
    (isClosed_eq continuous_re continuous_const)
    (fun t ht => or_assoc.2 (hU t ht)) (fun w hw => by
      rw [mem_singleton_iff, hvt]
      rcases hw.1 with h | h
      · exact absurd (h.symm.trans hw.2) (by positivity)
      · exact Complex.ext hw.2 h)
    ⟨by linarith [hva.1], hva.2.le⟩ (by simp [g0]) (by simp [gπ]) ht
  -- the quarter turn
  have hrot (t : ℝ) : -I * exp (t * I) = exp ((t - π / 2 : ℝ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub]
    simp only [ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, div_I]
    ring
  have hrot' (t : ℝ) : -I * exp (t * I) = exp ((t + 3 * π / 2 : ℝ) * I) := by
    rw [hrot, show t + 3 * π / 2 = t - π / 2 + 2 * π by ring, ← Circle.coe_exp, ← Circle.coe_exp,
      Circle.exp_add_two_pi]
  have hm : MapsTo (fun z : ℂ => -I * z) (ball 0 1) (ball 0 1) := fun z hz => by simpa using hz
  have hm' : MapsTo (fun z : ℂ => -I * z) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    simpa using hz
  have hre (z : ℂ) : (Φ z / π).re = (Φ z).re / π := div_ofReal_re _ _
  have hima (z : ℂ) : (Φ z / π).im = (Φ z).im / π := div_ofReal_im _ _
  refine ⟨fun z => Φ (-I * z) / π, arg v - 3 * π / 2, ⟨by linarith [hva.1], by linarith [hva.2]⟩,
    (hc.comp (by fun_prop) hm').div_const _, fun z hz w hw e => ?_,
    (hd.comp (by fun_prop) hm).div_const _, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h := hi (mem_closedBall_zero_iff.1 (hm' hz)) (mem_closedBall_zero_iff.1 (hm' hw))
      ((div_left_inj' (ofReal_ne_zero.2 hπ.ne')).1 e)
    exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) h
  · ext w
    have hw : w ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 ↔
        w * π ∈ BorderedFloer.ConformalRectangle.openRect := by
      simp only [BorderedFloer.ConformalRectangle.openRect, mem_reProdIm, mem_Ioo, re_mul_ofReal,
        im_mul_ofReal]
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    rw [hw, ← him]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hm hz, by field_simp⟩
    · rintro ⟨z, hz, e⟩
      refine ⟨I * z, by simpa using hz, ?_⟩
      beta_reduce
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, e]
      field_simp
  · rw [hre, hrot, (k1 ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 (by linarith [ht.2])]
    field_simp
  · rw [hima, hrot, hlow _ (norm_exp_ofReal_mul_I _)]
    · field_simp
    · rw [exp_ofReal_mul_I_im]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
  · rw [hre, hrot', (k2 ⟨by linarith [ht.1, hva.1], by linarith [ht.2]⟩).2 (by linarith [ht.1]),
      zero_div]
  · have ht' : t + 3 * π / 2 ∈ Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2, hva.2]⟩
    have a1 : (g (t + 3 * π / 2)).im = 0 ∨ (g (t + 3 * π / 2)).re = 0 :=
      (k1 ht').2 (by linarith [ht.1])
    have a2 : (g (t + 3 * π / 2)).re = 2 * π ∨ (g (t + 3 * π / 2)).im = 0 :=
      (k2 ht').1 (by linarith [ht.2])
    have a3 : (g (t + 3 * π / 2)).im = 0 := by
      rcases a1 with a1 | a1
      · exact a1
      · exact a2.resolve_left fun h => absurd (h.symm.trans a1) (by positivity)
    rw [hima, hrot']
    exact div_eq_zero_iff.2 (Or.inl a3)

/-- The conformal map of the disk onto the rectangle. -/
def conformalRectangle : ℂ → ℂ := exists_conformalRectangle.choose

/-- The angle of the point that the conformal map carries to the fourth corner. -/
def fourthAngle : ℝ := exists_conformalRectangle.choose_spec.choose

/-- The properties of the conformal map. -/
theorem conformalRectangle_spec : fourthAngle ∈ Ioo (-π) (-(π / 2)) ∧
    ContinuousOn conformalRectangle (closedBall 0 1) ∧ InjOn conformalRectangle (closedBall 0 1) ∧
    DifferentiableOn ℂ conformalRectangle (ball 0 1) ∧
    conformalRectangle '' ball 0 1 = Ioo 0 2 ×ℂ Ioo (-1) 0 ∧
    (∀ t ∈ Icc (π / 2) π, (conformalRectangle (exp (t * I))).re = 2) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2), (conformalRectangle (exp (t * I))).im = -1) ∧
    (∀ t ∈ Icc fourthAngle (-(π / 2)), (conformalRectangle (exp (t * I))).re = 0) ∧
    ∀ t ∈ Icc (-π) fourthAngle, (conformalRectangle (exp (t * I))).im = 0 :=
  exists_conformalRectangle.choose_spec.choose_spec

/-- The values of the conformal map at three corners. -/
theorem conformalRectangle_corners : conformalRectangle (-1) = 2 ∧ conformalRectangle I = 2 - I ∧
    conformalRectangle (-I) = -I := by
  obtain ⟨hθ, -, -, -, -, h0, h1, h2, h3⟩ := conformalRectangle_spec
  have hπ := Real.pi_pos
  have e1 : exp ((π / 2 : ℝ) * I) = I := by simp [exp_pi_div_two_mul_I]
  have e2 : exp ((-(π / 2) : ℝ) * I) = -I := exp_neg_pi_div_two_mul_I
  have e3 : exp ((-π : ℝ) * I) = -1 := by
    rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]
    norm_num
  have a1 := h0 π ⟨by linarith, le_rfl⟩
  have a2 := h3 (-π) ⟨le_rfl, hθ.1.le⟩
  have b1 := h0 (π / 2) ⟨le_rfl, by linarith⟩
  have b2 := h1 (π / 2) ⟨by linarith, le_rfl⟩
  have c1 := h1 (-(π / 2)) ⟨le_rfl, by linarith⟩
  have c2 := h2 (-(π / 2)) ⟨hθ.2.le, le_rfl⟩
  rw [exp_pi_mul_I] at a1
  rw [e3] at a2
  rw [e1] at b1 b2
  rw [e2] at c1 c2
  exact ⟨Complex.ext (by simp [a1]) (by simp [a2]), Complex.ext (by simp [b1]) (by simp [b2]),
    Complex.ext (by simp [c2]) (by simp [c1])⟩

/-- The two kinds of sides, on the right half of the circle and on the left half. -/
theorem conformalRectangle_sides {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (conformalRectangle z).im = -1) ∧
      (z.re ≤ 0 → (conformalRectangle z).re = 2 ∨ (conformalRectangle z).re = 0 ∨
        (conformalRectangle z).im = 0) := by
  obtain ⟨hθ, -, -, -, -, h0, h1, h2, h3⟩ := conformalRectangle_spec
  have hza : z = exp (arg z * I) := by
    have := norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at this
    exact this.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hza]
    exact h1 _ (abs_le.1 (abs_arg_le_pi_div_two_iff.2 h))
  · rw [hza]
    have h' : π / 2 ≤ |arg z| := not_lt.1 fun h' => (abs_arg_lt_pi_div_two_iff.1 h').elim
      h.not_gt fun h => by simp [h] at hz
    rcases le_abs.1 h' with h' | h'
    · exact Or.inl (h0 _ ⟨h', arg_le_pi z⟩)
    · rcases le_total (arg z) fourthAngle with h4 | h4
      · exact Or.inr (Or.inr (h3 _ ⟨(neg_pi_lt_arg z).le, h4⟩))
      · exact Or.inr (Or.inl (h2 _ ⟨h4, by linarith⟩))

/-- The image of the closed disk is the closed rectangle. -/
theorem image_conformalRectangle :
    conformalRectangle '' closedBall 0 1 = Icc 0 2 ×ℂ Icc (-1) 0 := by
  obtain ⟨-, hc, -, -, him, -⟩ := conformalRectangle_spec
  have hcl : closure (Ioo 0 2 ×ℂ Ioo (-1) 0) = Icc (0 : ℝ) 2 ×ℂ Icc (-1) 0 := by
    rw [closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  rw [← hcl, ← him]
  refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed)
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
  exact hc.image_closure

/-- A holomorphic map of the disk that carries the circle to the lines through the sides of the
rectangle, and that is not constant, has its values in the rectangle. -/
theorem mapsTo_rectangle {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1))
    (hs : ∀ z : ℂ, ‖z‖ = 1 → (g z).re = 2 ∨ (g z).re = 0 ∨ (g z).im = 0 ∨ (g z).im = -1)
    (hne : g I ≠ g (-I)) : MapsTo g (closedBall 0 1) (Icc 0 2 ×ℂ Icc (-1) 0) := by
  have hK : IsClosed (Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0) := isClosed_Icc.reProdIm isClosed_Icc
  have hI : ∀ w : ℂ, w = I ∨ w = -I → w ∈ closedBall (0 : ℂ) 1 := by
    rintro w (rfl | rfl) <;> simp
  obtain ⟨R, hR⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isBounded.exists_norm_le
  -- no value off the lines and off the rectangle: such a point escapes to infinity
  have havoid (p : ℂ) (hp : p ∉ Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0)
      (hl : p.re ≠ 2 ∧ p.re ≠ 0 ∧ p.im ≠ 0 ∧ p.im ≠ -1) : p ∉ g '' closedBall 0 1 := by
    obtain ⟨v, hv, hv'⟩ : ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → (p + t * v).re ≠ 2 ∧
        (p + t * v).re ≠ 0 ∧ (p + t * v).im ≠ 0 ∧ (p + t * v).im ≠ -1 := by
      simp only [mem_reProdIm, mem_Icc, not_and_or, not_le] at hp
      rcases hp with (h | h) | (h | h)
      · exact ⟨-1, by simp, fun t ht => ⟨by simp; linarith, by simp; linarith, by simp [hl.2.2.1],
          by simp [hl.2.2.2]⟩⟩
      · exact ⟨1, by simp, fun t ht => ⟨by simp; linarith, by simp; linarith, by simp [hl.2.2.1],
          by simp [hl.2.2.2]⟩⟩
      · exact ⟨-I, by simp, fun t ht => ⟨by simp [hl.1], by simp [hl.2.1], by simp; linarith,
          by simp; linarith⟩⟩
      · exact ⟨I, by simp, fun t ht => ⟨by simp [hl.1], by simp [hl.2.1], by simp; linarith,
          by simp; linarith⟩⟩
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine Set.disjoint_left.1 (QuarterDisc.disjoint_image_of_escape hc hd
      (A := {w | w.re = 2 ∨ w.re = 0 ∨ w.im = 0 ∨ w.im = -1}) hs
      (isPreconnected_Ici.image (fun t : ℝ => p + t * v) (by fun_prop)) ?_
      ⟨p + ((|R| + ‖p‖ + 1) / ‖v‖ : ℝ) * v, ⟨_, mem_Ici.2 (by positivity), rfl⟩, fun h => ?_⟩)
      ⟨0, self_mem_Ici, by simp⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h
      obtain ⟨h1, h2, h3, h4⟩ := hv' t ht
      rcases h with h | h | h | h
      exacts [h1 h, h2 h, h3 h, h4 h]
    · have h1 := norm_sub_norm_le ((((|R| + ‖p‖ + 1) / ‖v‖ : ℝ) : ℂ) * v) (-p)
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne', add_comm _ p] at h1
      linarith [le_abs_self R, hR _ h]
  have hball : MapsTo g (ball 0 1) (Icc 0 2 ×ℂ Icc (-1) 0) := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · have h := EqOn.of_subset_closure (g := fun _ => w) hw hc continuousOn_const
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
      exact absurd ((h (hI _ (Or.inl rfl))).trans (h (hI _ (Or.inr rfl))).symm) hne
    · intro z hz
      by_contra hzK
      have hV : IsOpen (g '' (ball 0 1 ∩ g ⁻¹' (Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0)ᶜ)) :=
        ho _ inter_subset_left
          ((hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hK.isOpen_compl)
      -- a point near the value that is off the lines
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          g z + t * (1 + I) ∈ g '' (ball 0 1 ∩ g ⁻¹' (Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0)ᶜ) := by
        have h1 : ContinuousAt (fun t : ℝ => g z + t * (1 + I)) 0 := by fun_prop
        exact (h1.eventually (hV.mem_nhds (by
          simpa using ⟨z, ⟨by simpa using hz, hzK⟩, rfl⟩))).filter_mono nhdsWithin_le_nhds
      have hoff (a b : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t ≠ b := by
        rcases eq_or_ne a b with rfl | hab
        · filter_upwards [self_mem_nhdsWithin] with t ht h
          have : (0 : ℝ) < t := ht
          linarith
        · have h1 : ContinuousAt (fun t : ℝ => a + t) 0 := by fun_prop
          exact (h1.eventually_ne (by simpa using hab)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨y, hy, e⟩, h1, h2, h3, h4⟩ := (hev.and ((hoff (g z).re 2).and
        ((hoff (g z).re 0).and ((hoff (g z).im 0).and (hoff (g z).im (-1)))))).exists
      refine havoid (g z + t * (1 + I)) (e ▸ hy.2) ⟨?_, ?_, ?_, ?_⟩
        ⟨y, ball_subset_closedBall hy.1, e⟩ <;> simpa
  intro z hz
  refine closure_minimal hball.image_subset hK
    ((hc.mono (by rw [closure_ball _ one_ne_zero])).image_closure ⟨z, ?_, rfl⟩)
  rwa [closure_ball _ one_ne_zero]

/-- The inverse of the conformal map carries two kinds of sides to the two halves of the circle. -/
theorem isTriangleRegion_rectangle : IsTriangleRegion (Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0)
    {w | w.im = -1} {w | w.re = 2 ∨ w.re = 0 ∨ w.im = 0}
    (Function.invFunOn conformalRectangle (closedBall 0 1)) conformalRectangle := by
  obtain ⟨-, hFc, hFi, hFd, him, -⟩ := conformalRectangle_spec
  obtain ⟨v1, v2, v3⟩ := conformalRectangle_corners
  have himc := image_conformalRectangle
  set Φ := Function.invFunOn conformalRectangle (closedBall 0 1)
  have hl : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (conformalRectangle z) = z := hFi.leftInvOn_invFunOn
  have hΦc : ContinuousOn Φ (Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0) := by
    rw [← himc]
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨conformalRectangle '' (closedBall 0 1 ∩ t),
      (((isCompact_closedBall 0 1).inter_right ht).image_of_continuousOn
        (hFc.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz, by simpa [hl z hz] using hp⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, hp⟩
      exact ⟨by simpa [hl z hz] using hzt, hp⟩
  have hI : I ∈ closedBall (0 : ℂ) 1 := by simp
  have hI' : -I ∈ closedBall (0 : ℂ) 1 := by simp
  have hmem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
      (h : conformalRectangle z ∉ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0) : ‖z‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h' => h ?_)
    exact him ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 h')
  refine ⟨hΦc, ?_, ?_, hFc, fun z hz => himc ▸ mem_image_of_mem _ hz, hl, ?_, fun z hz =>
    mdifferentiableAt_iff_differentiableAt.2 (hFd.differentiableAt (isOpen_ball.mem_nhds hz)),
    ?_, ?_⟩
  · rw [← himc]
    rintro _ ⟨z, hz, rfl⟩
    exact (hl z hz).symm ▸ hz
  · rw [← himc]
    rintro _ ⟨z, hz, rfl⟩
    rw [hl z hz]
  · rw [interior_reProdIm, interior_Icc, interior_Icc]
    intro p hp
    have hp' := hp
    rw [← him] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    have hopen : IsOpen (Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0) := isOpen_Ioo.reProdIm isOpen_Ioo
    refine mdifferentiableAt_iff_differentiableAt.2 (HasDerivAt.of_local_left_inverse
      (f := conformalRectangle) (f' := deriv conformalRectangle z) ?_ ?_
      (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hFd
        (hFi.mono ball_subset_closedBall) hz) ?_).differentiableAt
    · refine (hΦc.continuousAt (mem_of_superset (hopen.mem_nhds hp') ?_))
      exact fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    · rw [hl z (ball_subset_closedBall hz)]
      exact (hFd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    · filter_upwards [hopen.mem_nhds hp'] with w hw
      rw [← him] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [hl v (ball_subset_closedBall hv)]
  · rw [← himc]
    rintro _ ⟨z, hz, rfl⟩ hp
    rw [hl z hz]
    have hz1 := hmem hz fun h => h.2.1.ne' hp
    refine ⟨hz1, (le_total 0 z.re).elim id fun h => ?_⟩
    rcases (conformalRectangle_sides hz1).2 h with h' | h' | h'
    · rw [hFi hz hI ((Complex.ext (by simpa using h') (by simpa using hp)).trans v2.symm)]
      simp
    · rw [hFi hz hI' ((Complex.ext (by simpa using h') (by simpa using hp)).trans v3.symm)]
      simp
    · exact absurd (hp.symm.trans h') (by norm_num)
  · rw [← himc]
    rintro _ ⟨z, hz, rfl⟩ hp
    rw [hl z hz]
    have hz1 := hmem hz fun h => by
      rcases hp with hp | hp | hp
      exacts [h.1.2.ne hp, h.1.1.ne' hp, h.2.2.ne hp]
    refine ⟨hz1, (le_total z.re 0).elim id fun h => ?_⟩
    have h4 := (conformalRectangle_sides hz1).1 h
    rcases hp with h' | h' | h'
    · rw [hFi hz hI ((Complex.ext (by simpa using h') (by simpa using h4)).trans v2.symm)]
      simp
    · rw [hFi hz hI' ((Complex.ext (by simpa using h') (by simpa using h4)).trans v3.symm)]
      simp
    · exact absurd (h4.symm.trans h') (by norm_num)

/-- The conformal map is the only holomorphic map of the disk with its values at `-1`, `i` and `-i`
that carries the right half of the circle to the line through one side and the left half to the
lines through the others. -/
theorem eqOn_conformalRectangle {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (g z).im = -1)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (g z).re = 2 ∨ (g z).re = 0 ∨ (g z).im = 0)
    (h1 : g (-1) = 2) (h2 : g I = 2 - I) (h3 : g (-I) = -I) :
    EqOn g conformalRectangle (closedBall 0 1) := by
  obtain ⟨v1, v2, v3⟩ := conformalRectangle_corners
  refine isTriangleRegion_rectangle.eqOn_inverse hc ?_ (fun z hz =>
    mdifferentiableAt_iff_differentiableAt.2 (hd.differentiableAt (isOpen_ball.mem_nhds hz)))
    hA hB ?_
  · refine mapsTo_rectangle hc hd (fun z hz => ?_) (by rw [h2, h3]; simp)
    rcases le_total 0 z.re with h | h
    · exact Or.inr (Or.inr (Or.inr (hA z hz h)))
    · rcases hB z hz h with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · rintro z (rfl | rfl | rfl)
    exacts [h3.trans v3.symm, h1.trans v1.symm, h2.trans v2.symm]

end Published2.WhitneyPolygon
