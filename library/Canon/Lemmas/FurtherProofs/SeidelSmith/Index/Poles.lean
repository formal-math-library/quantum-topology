/-
The phases of a function of the strip with poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Phase

/-!
# Functions of the strip with poles

A continuous function of the strip turns with two speeds at the ends and with two phases along the
edges.  Each pole of it adds its order in full turns to the difference of the speeds.

## Main results

* `SeidelSmith.StripIndex.speed_sub_speed_of_poles`: the speeds of a function with poles.
-/

open HeegaardFloer Set Filter Topology Complex

noncomputable section

namespace SeidelSmith.StripIndex

/-- Products of functions that turn with constant speeds at an end. -/
theorem eventually_mul_sub_le {l : Filter ℝ} {b c : ℝ × ℝ → ℂ} {b' c' : ℝ → ℂ} {B C : ℝ}
    (hb : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ‖b (s, t)‖ ≤ B) (hc' : ∀ s ∈ Icc (0 : ℝ) 1, ‖c' s‖ ≤ C)
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖b (s, t) - b' s‖ ≤ ε)
    (h' : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖c (s, t) - c' s‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖b (s, t) * c (s, t) - b' s * c' s‖ ≤ ε := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 0 (left_mem_Icc.2 zero_le_one))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc' 0 (left_mem_Icc.2 zero_le_one))
  filter_upwards [h (ε / (2 * (C + 1))) (by positivity), h' (ε / (2 * (B + 1))) (by positivity)]
    with t ht ht' s hs
  have h1 : b (s, t) * c (s, t) - b' s * c' s =
      b (s, t) * (c (s, t) - c' s) + (b (s, t) - b' s) * c' s := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h2 := mul_le_mul (hb t s hs) (ht' s hs) (norm_nonneg _) hB
  have h3 := mul_le_mul (ht s hs) (hc' s hs) (norm_nonneg _) (by positivity)
  have h4 : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h5 : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- The coordinate of the strip in the lower half plane. -/
def lowerPoint (q : ℝ × ℝ) : ℂ := exp (-(Real.pi * (q.1 + q.2 * I) * I))

theorem lowerPoint_eq (q : ℝ × ℝ) :
    lowerPoint q = Real.exp (Real.pi * q.2) * exp ((q.1 * -Real.pi : ℝ) * I) := by
  rw [lowerPoint, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  linear_combination (-(Real.pi : ℂ) * q.2) * I_sq

theorem continuous_lowerPoint : Continuous lowerPoint := by
  unfold lowerPoint
  fun_prop

theorem lowerPoint_zero (t : ℝ) : lowerPoint (0, t) = Real.exp (Real.pi * t) := by
  simp [lowerPoint_eq]

theorem lowerPoint_one (t : ℝ) : lowerPoint (1, t) = -Real.exp (Real.pi * t) := by
  rw [lowerPoint_eq]
  simp [exp_neg]

theorem norm_lowerPoint (q : ℝ × ℝ) : ‖lowerPoint q‖ = Real.exp (Real.pi * q.2) := by
  rw [lowerPoint_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    Real.abs_exp]

theorem im_lowerPoint_neg {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (0 : ℝ) 1) : (lowerPoint q).im < 0 := by
  rw [lowerPoint_eq, im_ofReal_mul, exp_ofReal_mul_I_im, mul_neg, Real.sin_neg, mul_neg,
    neg_lt_zero]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hq.1 Real.pi_pos) ?_)
  exact (mul_lt_mul_of_pos_right hq.2 Real.pi_pos).trans_eq (one_mul _)

/-- The coordinate in the half plane is injective. -/
theorem eq_of_lowerPoint_eq {q q₀ : ℝ × ℝ} (hq : q ∈ strip) (hq₀ : q₀.1 ∈ Ioo (0 : ℝ) 1)
    (h : lowerPoint q = lowerPoint q₀) : q = q₀ := by
  have h1 : q.2 = q₀.2 := by
    have h2 := congrArg norm h
    rw [norm_lowerPoint, norm_lowerPoint, Real.exp_eq_exp] at h2
    exact mul_left_cancel₀ Real.pi_ne_zero h2
  have h3 : exp ((q.1 * -Real.pi : ℝ) * I) = exp ((q₀.1 * -Real.pi : ℝ) * I) := by
    rw [lowerPoint_eq, lowerPoint_eq, h1] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  have h4 : q.1 = q₀.1 - 2 * n := by
    have h5 := congrArg im hn
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, add_im, intCast_re, intCast_im, re_ofNat,
      im_ofNat, mul_re] at h5
    have h6 := Real.pi_pos
    have h7 : -(Real.pi * q.1) = -(Real.pi * (q₀.1 - 2 * n)) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero (neg_injective h7)
  have h8 : n = 0 := by
    obtain ⟨h9, h10⟩ := hq.1
    have h11 : (-1 : ℝ) < n := by linarith [hq₀.2, hq₀.1]
    have h12 : (n : ℝ) < 1 := by linarith [hq₀.2, hq₀.1]
    have h13 : (-1 : ℤ) < n := by exact_mod_cast h11
    have h14 : n < (1 : ℤ) := by exact_mod_cast h12
    omega
  exact Prod.ext (by rw [h4, h8]; simp) h1

/-- A function of the strip with one zero. -/
def poleFactor (q₀ q : ℝ × ℝ) : ℂ :=
  (lowerPoint q - lowerPoint q₀) / (1 + Real.exp (Real.pi * q.2))

theorem continuous_poleFactor (q₀ : ℝ × ℝ) : Continuous (poleFactor q₀) := by
  refine (continuous_lowerPoint.sub continuous_const).div (by fun_prop) fun q => ?_
  exact_mod_cast (add_pos one_pos (Real.exp_pos _)).ne'

theorem poleFactor_ne_zero {q₀ q : ℝ × ℝ} (hq₀ : q₀.1 ∈ Ioo (0 : ℝ) 1) (hq : q ∈ strip)
    (h : q ≠ q₀) : poleFactor q₀ q ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.2 fun h' => h (eq_of_lowerPoint_eq hq hq₀ h')) ?_
  exact_mod_cast (add_pos one_pos (Real.exp_pos _)).ne'

/-- The zero is simple. -/
theorem exists_tendsto_poleFactor (q₀ : ℝ × ℝ) : ∃ m ≠ 0,
    Tendsto (fun q : ℝ × ℝ => poleFactor q₀ q / ((q.1 + q.2 * I) - (q₀.1 + q₀.2 * I))) (𝓝[≠] q₀)
      (𝓝 m) := by
  set g : ℂ → ℂ := fun ζ => exp (-(Real.pi * ζ * I)) with hg
  have h1 : HasDerivAt g (exp (-(Real.pi * (q₀.1 + q₀.2 * I) * I)) * -(Real.pi * I))
      (q₀.1 + q₀.2 * I) := by
    refine HasDerivAt.cexp ((((hasDerivAt_id' _).const_mul _).mul_const I).fun_neg.congr_deriv ?_)
    rw [mul_one]
  have h2 : Tendsto (fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ)) (𝓝[≠] q₀) (𝓝[≠] (q₀.1 + q₀.2 * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) q₀).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq h
    refine hq (Prod.ext ?_ ?_)
    · simpa using congrArg re h
    · simpa using congrArg im h
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).comp h2
  have h4 : Tendsto (fun q : ℝ × ℝ => (1 + Real.exp (Real.pi * q.2) : ℂ)⁻¹) (𝓝[≠] q₀)
      (𝓝 (1 + Real.exp (Real.pi * q₀.2) : ℂ)⁻¹) := by
    refine Tendsto.inv₀ ((Continuous.tendsto (by fun_prop) q₀).mono_left nhdsWithin_le_nhds) ?_
    exact_mod_cast (add_pos one_pos (Real.exp_pos _)).ne'
  refine ⟨_, mul_ne_zero (mul_ne_zero (exp_ne_zero _) (neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2
    Real.pi_ne_zero) I_ne_zero))) (inv_ne_zero ?_), (h3.mul h4).congr fun q => ?_⟩
  · exact_mod_cast (add_pos one_pos (Real.exp_pos (Real.pi * q₀.2))).ne'
  · rw [Function.comp_apply, slope_def_field, poleFactor]
    simp only [hg, lowerPoint]
    ring

theorem norm_poleFactor_le (q₀ q : ℝ × ℝ) : ‖poleFactor q₀ q‖ ≤ 1 + ‖lowerPoint q₀‖ := by
  have h1 := Real.exp_pos (Real.pi * q.2)
  have h2 : ‖(1 + Real.exp (Real.pi * q.2) : ℂ)‖ = 1 + Real.exp (Real.pi * q.2) := by
    rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [poleFactor, norm_div, h2, div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_lowerPoint]
  nlinarith [norm_nonneg (lowerPoint q₀)]

/-- At the lower end the function is constant. -/
theorem eventually_atBot_poleFactor (q₀ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, ‖poleFactor q₀ (s, t) - -lowerPoint q₀‖ ≤ ε := by
  have h : Tendsto (fun t : ℝ => Real.exp (Real.pi * t) * (1 + ‖lowerPoint q₀‖)) atBot
      (𝓝 (0 * (1 + ‖lowerPoint q₀‖))) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)).mul_const _
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with t ht s _
  have h1 := Real.exp_pos (Real.pi * t)
  have h2 : (1 + Real.exp (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast (add_pos one_pos h1).ne'
  have h3 : poleFactor q₀ (s, t) - -lowerPoint q₀ =
      (lowerPoint (s, t) + lowerPoint q₀ * Real.exp (Real.pi * t)) /
        (1 + Real.exp (Real.pi * t)) := by
    rw [poleFactor, sub_neg_eq_add, div_add' _ _ _ h2]
    congr 1
    ring
  have h4 : ‖(1 + Real.exp (Real.pi * t) : ℂ)‖ = 1 + Real.exp (Real.pi * t) := by
    rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3, norm_div, h4, div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_lowerPoint, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
  nlinarith

/-- At the upper end the function turns by half a turn. -/
theorem eventually_atTop_poleFactor (q₀ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖poleFactor q₀ (s, t) - exp ((s * -Real.pi : ℝ) * I)‖ ≤ ε := by
  have h : Tendsto (fun t : ℝ => (1 + ‖lowerPoint q₀‖) / (1 + Real.exp (Real.pi * t))) atTop
      (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))).const_div_atTop _
  filter_upwards [h.eventually (gt_mem_nhds hε)] with t ht s _
  have h1 := Real.exp_pos (Real.pi * t)
  have h2 : (1 + Real.exp (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast (add_pos one_pos h1).ne'
  have h3 : poleFactor q₀ (s, t) - exp ((s * -Real.pi : ℝ) * I) =
      -(exp ((s * -Real.pi : ℝ) * I) + lowerPoint q₀) / (1 + Real.exp (Real.pi * t)) := by
    rw [poleFactor, lowerPoint_eq (s, t), div_sub' h2]
    congr 1
    ring
  have h4 : ‖(1 + Real.exp (Real.pi * t) : ℂ)‖ = 1 + Real.exp (Real.pi * t) := by
    rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ ht.le
  rw [h3, norm_div, norm_neg, h4]
  gcongr
  exact (norm_add_le _ _).trans_eq (by rw [norm_exp_ofReal_mul_I])

/-- On the edges the function lies in the upper half plane. -/
theorem im_poleFactor_pos {q₀ : ℝ × ℝ} (hq₀ : q₀.1 ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s = 0 ∨ s = 1)
    (t : ℝ) : 0 < (poleFactor q₀ (s, t)).im := by
  have h1 : (lowerPoint (s, t)).im = 0 := by
    obtain rfl | rfl := hs
    · rw [lowerPoint_zero, ofReal_im]
    · rw [lowerPoint_one, neg_im, ofReal_im, neg_zero]
  rw [poleFactor, ← ofReal_one, ← ofReal_add, div_ofReal_im, sub_im, h1, zero_sub]
  exact div_pos (neg_pos.2 (im_lowerPoint_neg hq₀)) (add_pos one_pos (Real.exp_pos _))

/-- The argument of the function along an edge. -/
theorem continuous_arg_poleFactor {q₀ : ℝ × ℝ} (hq₀ : q₀.1 ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s = 0 ∨ s = 1) : Continuous fun t => arg (poleFactor q₀ (s, t)) :=
  continuous_iff_continuousAt.2 fun t => (continuousAt_arg (Or.inr (im_poleFactor_pos hq₀ hs
    t).ne')).comp (f := fun t => poleFactor q₀ (s, t))
      ((continuous_poleFactor q₀).comp (by fun_prop)).continuousAt

theorem tendsto_arg_poleFactor_atBot {q₀ : ℝ × ℝ} (hq₀ : q₀.1 ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => arg (poleFactor q₀ (s, t))) atBot (𝓝 (arg (-lowerPoint q₀))) := by
  refine (continuousAt_arg (Or.inr ?_)).tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  · rw [neg_im]
    exact (neg_pos.2 (im_lowerPoint_neg hq₀)).ne'
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [eventually_atBot_poleFactor q₀ (half_pos hε)] with t ht
    rw [dist_zero_right, norm_norm]
    exact (ht s hs).trans_lt (half_lt_self hε)

theorem tendsto_poleFactor_atTop (q₀ : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => poleFactor q₀ (s, t)) atTop (𝓝 (exp ((s * -Real.pi : ℝ) * I))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [eventually_atTop_poleFactor q₀ (half_pos hε)] with t ht
  rw [dist_zero_right, norm_norm]
  exact (ht s hs).trans_lt (half_lt_self hε)

/-- **Poles turn the speeds.** A continuous function of the strip without zeros and with the poles
`P`, repeated as often as their order, that is a real multiple of `exp (i f₀)` and `exp (i f₁)` on
the two edges and turns with the speeds `Φm` and `Φp` at the ends. -/
theorem speed_sub_speed_of_poles {P : Multiset (ℝ × ℝ)} (hP : ∀ q ∈ P, q.1 ∈ Ioo (0 : ℝ) 1)
    {c : ℝ × ℝ → ℂ} (hc : ContinuousOn c (strip \ {q | q ∈ P})) (h0 : ∀ q ∈ strip, q ∉ P → c q ≠ 0)
    (hpole : ∀ p ∈ P, ∃ l ≠ 0, Tendsto (fun q : ℝ × ℝ =>
      ((q.1 + q.2 * I) - (p.1 + p.2 * I)) ^ P.count p * c q) (𝓝[≠] p) (𝓝 l))
    {f₀ f₁ : ℝ → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (h₀ : ∀ t, ∃ r : ℝ, c (0, t) = r * exp (f₀ t * I))
    (h₁ : ∀ t, ∃ r : ℝ, c (1, t) = r * exp (f₁ t * I)) {f₀m f₀p f₁m f₁p : ℝ}
    (hf₀m : Tendsto f₀ atBot (𝓝 f₀m)) (hf₀p : Tendsto f₀ atTop (𝓝 f₀p))
    (hf₁m : Tendsto f₁ atBot (𝓝 f₁m)) (hf₁p : Tendsto f₁ atTop (𝓝 f₁p)) {Cm Cp : ℂ}
    (hCm : Cm ≠ 0) (hCp : Cp ≠ 0) {Φm Φp : ℝ}
    (hm : ∀ ε > 0, ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖c (s, t) - Cm * exp ((s * Φm : ℝ) * I)‖ ≤ ε)
    (hp : ∀ ε > 0, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖c (s, t) - Cp * exp ((s * Φp : ℝ) * I)‖ ≤ ε) :
    Φp - Φm = f₁p - f₁m - (f₀p - f₀m) + P.card * (2 * Real.pi) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  induction P using Multiset.induction_on generalizing c f₀ f₁ f₀m f₀p f₁m f₁p Cm Cp Φm Φp with
  | empty =>
    rw [Multiset.card_zero, Nat.cast_zero, zero_mul, add_zero]
    exact speed_sub_speed (by simpa using hc) (fun q hq => h0 q hq (Multiset.notMem_zero q)) hf₀ hf₁
      h₀ h₁ hf₀m hf₀p hf₁m hf₁p hCm hCp hm hp
  | cons q₀ P ih =>
  have hq₀ := hP q₀ (Multiset.mem_cons_self q₀ P)
  obtain ⟨m, hm0, hb⟩ := exists_tendsto_poleFactor q₀
  obtain ⟨l, hl, hql⟩ := hpole q₀ (Multiset.mem_cons_self q₀ P)
  set c' := Function.update (fun q => poleFactor q₀ q * c q) q₀ (m * l) with hc'
  have hedge : ∀ {q}, q ≠ q₀ → c' q = poleFactor q₀ q * c q := fun h => Function.update_of_ne h _ _
  have hne : ∀ {s t : ℝ}, s = 0 ∨ s = 1 → (s, t) ≠ q₀ := by
    rintro s t hs rfl
    obtain rfl | rfl := hs
    · exact hq₀.1.false
    · exact hq₀.2.false
  -- the order of the pole at `q₀` falls by one
  have hlim : Tendsto (fun q : ℝ × ℝ => ((q.1 + q.2 * I) - (q₀.1 + q₀.2 * I)) ^ P.count q₀ * c' q)
      (𝓝[≠] q₀) (𝓝 (m * l)) := by
    refine (hb.mul hql).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h : ((q.1 + q.2 * I) - (q₀.1 + q₀.2 * I) : ℂ) ≠ 0 := by
      refine sub_ne_zero.2 fun h => hq (Prod.ext ?_ ?_)
      · simpa using congrArg re h
      · simpa using congrArg im h
    rw [hedge hq, Multiset.count_cons_self, pow_succ, div_mul_eq_mul_div, div_eq_iff h]
    ring
  have hcont : ContinuousOn c' (strip \ {q | q ∈ P}) := fun q hq => by
    by_cases h : q = q₀
    · subst h
      refine (continuousAt_update_same.2 (hlim.congr' ?_)).continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with q' hq'
      rw [Multiset.count_eq_zero_of_notMem hq.2, pow_zero, one_mul, hedge hq']
    · refine (continuousWithinAt_update_of_ne h).2
        ((continuous_poleFactor q₀).continuousWithinAt.mul ?_)
      have h' : q ∉ q₀ ::ₘ P := fun h'' => (Multiset.mem_cons.1 h'').elim h hq.2
      refine (hc q ⟨hq.1, h'⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds h)]
        with q' hq' hne'
      exact ⟨hq'.1, fun h'' => (Multiset.mem_cons.1 h'').elim hne' hq'.2⟩
  have hne0 : ∀ q ∈ strip, q ∉ P → c' q ≠ 0 := fun q hq hqP => by
    by_cases h : q = q₀
    · rw [h, hc', Function.update_self]
      exact mul_ne_zero hm0 hl
    · rw [hedge h]
      exact mul_ne_zero (poleFactor_ne_zero hq₀ hq h)
        (h0 q hq fun h' => (Multiset.mem_cons.1 h').elim h hqP)
  have hpole' : ∀ p ∈ P, ∃ l ≠ 0, Tendsto (fun q : ℝ × ℝ =>
      ((q.1 + q.2 * I) - (p.1 + p.2 * I)) ^ P.count p * c' q) (𝓝[≠] p) (𝓝 l) := fun p hp => by
    by_cases hpq : p = q₀
    · exact ⟨_, mul_ne_zero hm0 hl, hpq ▸ hlim⟩
    obtain ⟨k, hk, hpk⟩ := hpole p (Multiset.mem_cons_of_mem hp)
    have hps : p ∈ strip := ⟨Ioo_subset_Icc_self (hP p (Multiset.mem_cons_of_mem hp)), mem_univ _⟩
    refine ⟨_, mul_ne_zero (poleFactor_ne_zero hq₀ hps hpq) hk,
      ((((continuous_poleFactor q₀).tendsto p).mono_left nhdsWithin_le_nhds).mul hpk).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hpq)] with q hq
    rw [hedge hq, Multiset.count_cons_of_ne hpq]
    ring
  have hphase : ∀ {s : ℝ} {f : ℝ → ℝ}, s = 0 ∨ s = 1 →
      (∀ t, ∃ r : ℝ, c (s, t) = r * exp (f t * I)) →
      ∀ t, ∃ r : ℝ, c' (s, t) = r * exp ((f t + arg (poleFactor q₀ (s, t)) : ℝ) * I) := by
    intro s f hs h t
    obtain ⟨r, hr⟩ := h t
    refine ⟨‖poleFactor q₀ (s, t)‖ * r, ?_⟩
    rw [hedge (hne hs), hr]
    nth_rw 1 [← norm_mul_exp_arg_mul_I (poleFactor q₀ (s, t))]
    push_cast
    rw [add_mul, exp_add]
    ring
  have hbm := (eventually_lt_atBot q₀.2).mono fun t ht s (_ : s ∈ Icc (0 : ℝ) 1) =>
    hedge (q := (s, t)) fun h => ht.ne (congrArg Prod.snd h)
  have hbp := (eventually_gt_atTop q₀.2).mono fun t ht s (_ : s ∈ Icc (0 : ℝ) 1) =>
    hedge (q := (s, t)) fun h => ht.ne' (congrArg Prod.snd h)
  have hnorm : ∀ (C : ℂ) (Φ : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ‖C * exp ((s * Φ : ℝ) * I)‖ ≤ ‖C‖ :=
    fun C Φ s _ => by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have htop : ∀ {s : ℝ} {a : ℝ}, s = 0 ∨ s = 1 → Tendsto arg
      (𝓝[{z | 0 ≤ z.im}] (exp ((s * -Real.pi : ℝ) * I))) (𝓝 a) →
      Tendsto (fun t => arg (poleFactor q₀ (s, t))) atTop (𝓝 a) := fun {s a} hs h =>
    h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_poleFactor_atTop q₀ (by
      obtain rfl | rfl := hs; exacts [h01, h11]),
      .of_forall fun t => (im_poleFactor_pos hq₀ hs t).le⟩)
  have ht0 : Tendsto (fun t => arg (poleFactor q₀ (0, t))) atTop (𝓝 0) := by
    refine htop (.inl rfl) ?_
    rw [zero_mul, ofReal_zero, zero_mul, exp_zero, ← arg_one]
    exact (continuousAt_arg (by simp)).continuousWithinAt
  have ht1 : Tendsto (fun t => arg (poleFactor q₀ (1, t))) atTop (𝓝 Real.pi) := by
    refine htop (.inr rfl) ?_
    have h1 : exp ((1 * -Real.pi : ℝ) * I) = -1 := by simp [exp_neg]
    rw [h1]
    exact tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simp) (by simp)
  have key := ih (fun q hq => hP q (Multiset.mem_cons_of_mem hq)) hcont hne0 hpole'
    (hf₀.add (continuous_arg_poleFactor hq₀ (.inl rfl)))
    (hf₁.add (continuous_arg_poleFactor hq₀ (.inr rfl))) (hphase (.inl rfl) h₀)
    (hphase (.inr rfl) h₁) (hf₀m.add (tendsto_arg_poleFactor_atBot hq₀ h01)) (hf₀p.add ht0)
    (hf₁m.add (tendsto_arg_poleFactor_atBot hq₀ h11)) (hf₁p.add ht1)
    (Cm := -lowerPoint q₀ * Cm) (Cp := Cp) (Φm := Φm) (Φp := -Real.pi + Φp)
    (mul_ne_zero (neg_ne_zero.2 (exp_ne_zero _)) hCm) hCp (fun ε hε => ?_) fun ε hε => ?_
  · rw [Multiset.card_cons, Nat.cast_succ]
    linarith
  · filter_upwards [hbm, eventually_mul_sub_le (fun t s _ => norm_poleFactor_le q₀ (s, t))
      (hnorm Cm Φm) (fun ε hε => eventually_atBot_poleFactor q₀ hε) hm hε] with t ht ht' s hs
    rw [ht s hs, mul_assoc]
    exact ht' s hs
  · filter_upwards [hbp, eventually_mul_sub_le (fun t s _ => norm_poleFactor_le q₀ (s, t))
      (hnorm Cp Φp) (fun ε hε => eventually_atTop_poleFactor q₀ hε) hp hε] with t ht ht' s hs
    have h1 : Cp * exp ((s * (-Real.pi + Φp) : ℝ) * I) =
        exp ((s * -Real.pi : ℝ) * I) * (Cp * exp ((s * Φp : ℝ) * I)) := by
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    rw [ht s hs, h1]
    exact ht' s hs

end SeidelSmith.StripIndex
