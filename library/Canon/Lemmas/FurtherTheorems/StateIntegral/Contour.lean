/-
Integrals of holomorphic functions along rays and around a parallelogram.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Integrals along rays and around a parallelogram

* `FurtherTheorems.StateIntegral.integral_ray_eq`: a ray may be turned through a sector in which the
  function decays exponentially.
* `FurtherTheorems.StateIntegral.boundaryIntegral_div_sq`: the integral of `H z / (z - c) ^ 2` around a
  parallelogram with centre `c`.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

variable {f : ℂ → ℂ} {s : Set ℂ}

/-- A point of a segment in a convex set. -/
theorem segment_mem (hs : Convex ℝ s) {p u : ℂ} {R r : ℝ} (hp : p ∈ s) (hq : p + R * u ∈ s)
    (hr : 0 ≤ r) (hr' : r ≤ R) : p + r * u ∈ s := by
  rcases hr.eq_or_lt with rfl | h0
  · simpa using hp
  have hR : 0 < R := h0.trans_le hr'
  have := hs hp hq (sub_nonneg.2 ((div_le_one hR).2 hr')) (div_nonneg hr hR.le) (by ring)
  convert! this using 1
  simp only [real_smul]
  push_cast
  have : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  field_simp
  ring

/-- On a convex set the integrals of a holomorphic function over segments are differences of the
values of one function. -/
theorem exists_integral_segment (hs : Convex ℝ s) (hf : DifferentiableOn ℂ f s) :
    ∃ F : ℂ → ℂ, ∀ (p u : ℂ) (R : ℝ), 0 ≤ R → p ∈ s → p + R * u ∈ s →
      ∫ r in (0 : ℝ)..R, f (p + r * u) * u = F (p + R * u) - F p := by
  obtain ⟨F, hF⟩ := hs.exists_forall_hasDerivWithinAt hf
  refine ⟨F, fun p u R hR hp hq => ?_⟩
  have hmem : MapsTo (fun r : ℝ => p + r * u) (Icc 0 R) s := fun r hr =>
    segment_mem hs hp hq hr.1 hr.2
  have hγ (r : ℝ) : HasDerivWithinAt (fun r : ℝ => p + r * u) u (Icc 0 R) r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const u).const_add p |>.hasDerivWithinAt
  have hd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (fun r : ℝ => F (p + r * u)) (f (p + r * u) * u)
      (Icc 0 R) r := fun r hr => by
    have := ((hF _ (hmem hr)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt r (hγ r)
      hmem
    simpa [mul_comm, Function.comp_def] using this
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => ((hd r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt)
    ((hf.continuousOn.comp (by fun_prop) hmem).mul_const u |>.intervalIntegrable_of_Icc hR)
  simpa using this

/-- **Turning a ray** through a sector in which the function decays exponentially. -/
theorem integral_ray_eq (hs : Convex ℝ s) (hf : DifferentiableOn ℂ f s) {p u v : ℂ} {C δ : ℝ}
    (hδ : 0 < δ) (hmem : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → p + r * u + r' * v ∈ s)
    (hC : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → ‖f (p + r * u + r' * v)‖ ≤ C * Real.exp (-δ * (r + r'))) :
    ∫ r in Ioi (0 : ℝ), f (p + r * u) * u = ∫ r in Ioi (0 : ℝ), f (p + r * v) * v := by
  obtain ⟨F, hF⟩ := exists_integral_segment hs hf
  have hp : p ∈ s := by simpa using hmem 0 0 le_rfl le_rfl
  have hint (w : ℂ) (hw : ∀ r : ℝ, 0 ≤ r → p + r * w ∈ s)
      (hw' : ∀ r : ℝ, 0 ≤ r → ‖f (p + r * w)‖ ≤ C * Real.exp (-δ * r)) :
      Tendsto (fun R : ℝ => F (p + R * w) - F p) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), f (p + r * w) * w)) := by
    have hi : IntegrableOn (fun r : ℝ => f (p + r * w) * w) (Ioi 0) := by
      refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hδ).const_mul C).mul_const ‖w‖)
        ((hf.continuousOn.comp (by fun_prop) fun r hr => hw r (le_of_lt hr)).mul_const
          w |>.aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw' r (le_of_lt hr)) (norm_nonneg _)
    refine (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hF p w R hR hp (hw R hR)
  have hu := hint u (fun r hr => by simpa using hmem r 0 hr le_rfl)
    fun r hr => by simpa using hC r 0 hr le_rfl
  have hv := hint v (fun r hr => by simpa using hmem 0 r le_rfl hr)
    fun r hr => by simpa using hC 0 r le_rfl hr
  refine tendsto_nhds_unique hu ?_
  have h0 : Tendsto (fun R : ℝ => F (p + R * u) - F (p + R * v)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => C * ‖u - v‖ * (R * Real.exp (-δ * R))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hδ)
      have := (this.const_mul δ⁻¹).const_mul (C * ‖u - v‖)
      rw [mul_zero, mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply, id, pow_one]
      rw [← mul_assoc δ⁻¹, ← mul_assoc δ⁻¹, inv_mul_cancel₀ hδ.ne', one_mul, neg_mul]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with R hR
    have h1 : p + R * v ∈ s := by simpa using hmem 0 R le_rfl hR
    have h2 : p + R * v + R * (u - v) ∈ s := by
      convert! hmem R 0 hR le_rfl using 1
      push_cast
      ring
    have := hF (p + R * v) (u - v) R hR h1 h2
    rw [show p + R * v + R * (u - v) = p + R * u by ring] at this
    rw [← this]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-δ * R) *
      ‖u - v‖) fun r hr => ?_).trans_eq ?_
    · rw [uIoc_of_le hR] at hr
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hC r (R - r) hr.1.le (sub_nonneg.2 hr.2)
      rw [show p + R * v + r * (u - v) = p + r * u + ((R - r : ℝ) : ℂ) * v by push_cast; ring]
      simpa using this
    · rw [sub_zero, abs_of_nonneg hR]
      ring
  simpa using h0.add hv

/-- The integral around the parallelogram with the corners `0`, `1`, `1 + τ` and `τ`. -/
def boundaryIntegral (τ : ℂ) (f : ℂ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..1, f t) + (∫ t in (0 : ℝ)..1, f (1 + t * τ) * τ) -
    (∫ t in (0 : ℝ)..1, f (τ + t)) - ∫ t in (0 : ℝ)..1, f (t * τ) * τ

/-- The parallelogram with the corners `0`, `1`, `1 + τ` and `τ`. -/
def parallelogram (τ : ℂ) : Set ℂ :=
  {z | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, z = x + y * τ}

theorem convex_parallelogram (τ : ℂ) : Convex ℝ (parallelogram τ) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩ a b ha hb hab
  refine ⟨a * x + b * x', convex_Icc 0 1 hx hx' ha hb hab, a * y + b * y',
    convex_Icc 0 1 hy hy' ha hb hab, ?_⟩
  simp only [real_smul]
  push_cast
  ring

/-- **Cauchy's theorem** for the parallelogram. -/
theorem boundaryIntegral_eq_zero {τ : ℂ} (hf : DifferentiableOn ℂ f (parallelogram τ)) :
    boundaryIntegral τ f = 0 := by
  obtain ⟨F, hF⟩ := exists_integral_segment (convex_parallelogram τ) hf
  have h0 : (0 : ℂ) ∈ parallelogram τ := ⟨0, by simp, 0, by simp, by simp⟩
  have h1 : (1 : ℂ) ∈ parallelogram τ := ⟨1, by simp, 0, by simp, by simp⟩
  have h2 : τ ∈ parallelogram τ := ⟨0, by simp, 1, by simp, by simp⟩
  have h3 : 1 + τ ∈ parallelogram τ := ⟨1, by simp, 1, by simp, by simp⟩
  have e1 := hF 0 1 1 zero_le_one h0 (by simpa using h1)
  have e2 := hF 1 τ 1 zero_le_one h1 (by simpa using h3)
  have e3 := hF τ 1 1 zero_le_one h2 (by simpa [add_comm] using h3)
  have e4 := hF 0 τ 1 zero_le_one h0 (by simpa using h2)
  simp only [mul_one, zero_add, ofReal_one, one_mul] at e1 e2 e3 e4
  rw [boundaryIntegral, e1, e2, e3, e4, add_comm τ 1]
  ring

/-- The integral along a side on which a primitive is known. -/
theorem integral_side {F : ℂ → ℂ} {p u : ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f (p + t * u)) (p + t * u))
    (hf : ContinuousOn (fun t : ℝ => f (p + t * u)) (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, f (p + t * u) * u = F (p + u) - F p := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F (p + t * u)) (f (p + t * u) * u) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have hγ : HasDerivAt (fun t : ℝ => p + t * u) u t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).const_add p
    exact (hF t ht).comp t hγ
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hf.mul_const u).intervalIntegrable_of_Icc zero_le_one)
  simpa using this

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ

/-- The coordinates of a point. -/
theorem coordinates_eq {x y x' y' : ℝ} (h : (x : ℂ) + y * τ = x' + y' * τ) : x = x' ∧ y = y' := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [add_im, ofReal_im, im_ofReal_mul, zero_add, mul_eq_mul_right_iff, hτ.ne',
    or_false] at h1
  subst h1
  simpa using h2

/-- A side does not pass through the centre. -/
theorem ne_centre {x y : ℝ} (h : x ≠ 1 / 2 ∨ y ≠ 1 / 2) : (x : ℂ) + y * τ - (1 + τ) / 2 ≠ 0 := by
  intro h0
  have := coordinates_eq hτ (x := x) (y := y) (x' := 1 / 2) (y' := 1 / 2) (by
    push_cast
    linear_combination h0)
  tauto

/-- The parallelogram is a neighbourhood of its centre. -/
theorem parallelogram_mem_nhds : parallelogram τ ∈ 𝓝 ((1 + τ) / 2) := by
  have hc : ((1 + τ) / 2).im / τ.im = 1 / 2 := by
    rw [div_ofNat_im, add_im, one_im, zero_add]
    field_simp
  have hy : Continuous fun z : ℂ => z.im / τ.im := continuous_im.div_const _
  have hx : Continuous fun z : ℂ => z.re - z.im / τ.im * τ.re :=
    continuous_re.sub (hy.mul_const _)
  have h1 := hy.continuousAt.eventually_mem (x := (1 + τ) / 2) (s := Icc 0 1)
    (by rw [hc]; exact Icc_mem_nhds (by norm_num) (by norm_num))
  have h2 := hx.continuousAt.eventually_mem (x := (1 + τ) / 2) (s := Icc 0 1) (by
    rw [hc, div_ofNat_re, add_re, one_re, show (1 + τ.re) / 2 - 1 / 2 * τ.re = 1 / 2 by ring]
    exact Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [h1, h2] with z hz hz'
  refine ⟨_, hz', _, hz, Complex.ext ?_ ?_⟩
  · simp
  · simp [hτ.ne']

/-- The integral of `1 / (z - c) ^ 2` around the parallelogram. -/
theorem boundaryIntegral_inv_sq :
    boundaryIntegral τ (fun z => ((z - (1 + τ) / 2) ^ 2)⁻¹) = 0 := by
  have key (p u : ℂ) (h : ∀ t ∈ Icc (0 : ℝ) 1, p + t * u - (1 + τ) / 2 ≠ 0) :=
    integral_side (f := fun z => ((z - (1 + τ) / 2) ^ 2)⁻¹) (p := p) (u := u)
      (F := fun z => -(z - (1 + τ) / 2)⁻¹)
      (fun t ht => by
        refine (((hasDerivAt_id (p + t * u)).sub_const ((1 + τ) / 2)).inv
          (h t ht)).neg.congr_deriv ?_
        simp [neg_div])
      (ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 2 (h t ht))
  have e1 := key 0 1 fun t _ => by
    simpa using ne_centre hτ (x := t) (y := 0) (Or.inr (by norm_num))
  have e2 := key 1 τ fun t _ => by
    simpa using ne_centre hτ (x := 1) (y := t) (Or.inl (by norm_num))
  have e3 := key τ 1 fun t _ => by
    simpa [add_comm] using ne_centre hτ (x := t) (y := 1) (Or.inr (by norm_num))
  have e4 := key 0 τ fun t _ => by
    simpa using ne_centre hτ (x := 0) (y := t) (Or.inl (by norm_num))
  simp only [mul_one, zero_add] at e1 e2 e3 e4
  rw [boundaryIntegral, e1, e2, e3, e4, add_comm τ 1]
  ring

/-- The integral of `1 / (z - c)` over two adjacent sides of the parallelogram. -/
theorem integral_two_sides :
    (∫ t in (0 : ℝ)..1, ((t : ℂ) - (1 + τ) / 2)⁻¹) +
      ∫ t in (0 : ℝ)..1, (1 + t * τ - (1 + τ) / 2)⁻¹ * τ = π * I := by
  set c := (1 + τ) / 2 with hc
  have hc0 : c ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [hc, hτ.ne'] at this
  have hn : 0 < normSq c := normSq_pos.2 hc0
  have him : c.im = τ.im / 2 := by simp [hc]
  have hre : c.re = (1 + τ.re) / 2 := by simp [hc]
  have hslit {z : ℂ} (h : 0 < c.im * z.re - c.re * z.im ∨ z = 0 ∨ z = 2 * c) :
      I * ((z - c) / c) ∈ slitPlane := by
    rcases h with h | rfl | rfl
    · left
      rw [I_mul_re, sub_div, div_self hc0, sub_im, one_im, sub_zero, div_im]
      have : z.im * c.re / normSq c - z.re * c.im / normSq c < 0 := by
        rw [← sub_div]
        exact div_neg_of_neg_of_pos (by linarith) hn
      linarith
    · right
      rw [zero_sub, neg_div, div_self hc0]
      simp
    · right
      rw [show 2 * c - c = c by ring, div_self hc0]
      simp
  have key (p u : ℂ) (h : ∀ t ∈ Icc (0 : ℝ) 1, I * ((p + t * u - c) / c) ∈ slitPlane) :=
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, p + t * u - c ≠ 0 := fun t ht h0 =>
      slitPlane_ne_zero (h t ht) (by rw [h0]; simp)
    integral_side (f := fun z => (z - c)⁻¹) (p := p) (u := u)
      (F := fun z => log (I * ((z - c) / c)))
      (fun t ht => by
        have := (((hasDerivAt_id (p + t * u)).sub_const c).div_const c |>.const_mul I).clog
          (h t ht)
        refine this.congr_deriv ?_
        have := hne t ht
        simp only [id]
        field_simp)
      (ContinuousOn.inv₀ (by fun_prop) hne)
  have e1 := key 0 1 fun t ht => hslit (by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp
    · left
      simp only [zero_add, mul_one, ofReal_re, ofReal_im, mul_zero, sub_zero, him]
      positivity)
  have e2 := key 1 τ fun t ht => hslit (by
    rcases ht.2.eq_or_lt with rfl | h0
    · right; right
      rw [hc]
      push_cast
      ring
    · left
      simp only [add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul, him, hre]
      nlinarith)
  simp only [mul_one, zero_add] at e1 e2
  rw [e1, e2, add_comm (_ - _), sub_add_sub_cancel, zero_sub, neg_div, div_self hc0,
    show 1 + τ - c = c by rw [hc]; ring, div_self hc0, mul_neg, mul_one, log_I, log_neg_I]
  ring

/-- The integral of `1 / (z - c)` around the parallelogram. -/
theorem boundaryIntegral_inv :
    boundaryIntegral τ (fun z => (z - (1 + τ) / 2)⁻¹) = 2 * π * I := by
  have h := integral_two_sides hτ
  have e3 : ∫ t in (0 : ℝ)..1, (τ + t - (1 + τ) / 2)⁻¹ =
      -∫ t in (0 : ℝ)..1, ((t : ℂ) - (1 + τ) / 2)⁻¹ := by
    rw [← intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t : ℝ => (τ + t - (1 + τ) / 2)⁻¹) 1
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← inv_neg]
    push_cast
    ring_nf
  have e4 : ∫ t in (0 : ℝ)..1, (t * τ - (1 + τ) / 2)⁻¹ * τ =
      -∫ t in (0 : ℝ)..1, (1 + t * τ - (1 + τ) / 2)⁻¹ * τ := by
    rw [← intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t : ℝ => (t * τ - (1 + τ) / 2)⁻¹ * τ) 1
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← neg_mul, ← inv_neg]
    push_cast
    ring_nf
  rw [boundaryIntegral, e3, e4]
  linear_combination 2 * h

/-- The sides do not pass through the centre. -/
theorem side_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) ∈ parallelogram τ \ {(1 + τ) / 2} ∧
      1 + t * τ ∈ parallelogram τ \ {(1 + τ) / 2} ∧
      τ + t ∈ parallelogram τ \ {(1 + τ) / 2} ∧ t * τ ∈ parallelogram τ \ {(1 + τ) / 2} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have key {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (h : x ≠ 1 / 2 ∨ y ≠ 1 / 2) : (x : ℂ) + y * τ ∈ parallelogram τ \ {(1 + τ) / 2} :=
    ⟨⟨x, hx, y, hy, rfl⟩, fun h' => ne_centre hτ h (sub_eq_zero.2 h')⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using key ht h0 (Or.inr (by norm_num))
  · simpa using key h1 ht (Or.inl (by norm_num))
  · simpa [add_comm] using key ht h1 (Or.inr (by norm_num))
  · simpa using key h0 ht (Or.inl (by norm_num))

/-- The integral depends on the values outside the centre only. -/
theorem boundaryIntegral_congr {g : ℂ → ℂ} (h : EqOn f g (parallelogram τ \ {(1 + τ) / 2})) :
    boundaryIntegral τ f = boundaryIntegral τ g := by
  rw [boundaryIntegral, boundaryIntegral]
  congr 1
  · congr 1
    · congr 1
      · exact intervalIntegral.integral_congr fun t ht =>
          h (side_mem hτ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).1
      · exact intervalIntegral.integral_congr fun t ht => congrArg (· * τ) <|
          h (side_mem hτ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).2.1
    · exact intervalIntegral.integral_congr fun t ht =>
        h (side_mem hτ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).2.2.1
  · exact intervalIntegral.integral_congr fun t ht => congrArg (· * τ) <|
      h (side_mem hτ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).2.2.2

/-- The integral is linear. -/
theorem boundaryIntegral_add_mul {g : ℂ → ℂ} (a : ℂ)
    (hf : ContinuousOn f (parallelogram τ \ {(1 + τ) / 2}))
    (hg : ContinuousOn g (parallelogram τ \ {(1 + τ) / 2})) :
    boundaryIntegral τ (fun z => f z + a * g z) =
      boundaryIntegral τ f + a * boundaryIntegral τ g := by
  have hint {k : ℂ → ℂ} (hk : ContinuousOn k (parallelogram τ \ {(1 + τ) / 2})) {γ : ℝ → ℂ}
      (hγ : Continuous γ) (h : MapsTo γ (Icc 0 1) (parallelogram τ \ {(1 + τ) / 2})) :
      IntervalIntegrable (fun t => k (γ t)) volume 0 1 :=
    (hk.comp hγ.continuousOn h).intervalIntegrable_of_Icc zero_le_one
  have key {γ : ℝ → ℂ} (hγ : Continuous γ)
      (h : MapsTo γ (Icc 0 1) (parallelogram τ \ {(1 + τ) / 2})) :
      ∫ t in (0 : ℝ)..1, (f (γ t) + a * g (γ t)) =
        (∫ t in (0 : ℝ)..1, f (γ t)) + a * ∫ t in (0 : ℝ)..1, g (γ t) := by
    rw [intervalIntegral.integral_add (hint hf hγ h) ((hint hg hγ h).const_mul a),
      intervalIntegral.integral_const_mul]
  simp only [boundaryIntegral, intervalIntegral.integral_mul_const]
  rw [key continuous_ofReal fun t ht => (side_mem hτ ht).1,
    key (by fun_prop) fun t ht => (side_mem hτ ht).2.1,
    key (by fun_prop) fun t ht => (side_mem hτ ht).2.2.1,
    key (by fun_prop) fun t ht => (side_mem hτ ht).2.2.2]
  ring

/-- **The integral around a double pole** at the centre of the parallelogram. -/
theorem boundaryIntegral_div_sq (hf : DifferentiableOn ℂ f (parallelogram τ)) :
    boundaryIntegral τ (fun z => f z / (z - (1 + τ) / 2) ^ 2) =
      2 * π * I * deriv f ((1 + τ) / 2) := by
  set c := (1 + τ) / 2 with hc
  have hn := parallelogram_mem_nhds hτ
  have h1 := (Complex.differentiableOn_dslope hn).2 hf
  have h2 := (Complex.differentiableOn_dslope hn).2 h1
  have hinv : ContinuousOn (fun z => (z - c)⁻¹) (parallelogram τ \ {c}) :=
    ContinuousOn.inv₀ (by fun_prop) fun z hz => sub_ne_zero.2 hz.2
  have hsq : ContinuousOn (fun z => ((z - c) ^ 2)⁻¹) (parallelogram τ \ {c}) :=
    ContinuousOn.inv₀ (by fun_prop) fun z hz => pow_ne_zero 2 (sub_ne_zero.2 hz.2)
  have h2' := h2.continuousOn.mono (sdiff_subset (t := {c}))
  have e : EqOn (fun z => f z / (z - c) ^ 2)
      (fun z => (dslope (dslope f c) c z + dslope f c c * (z - c)⁻¹) + f c * ((z - c) ^ 2)⁻¹)
      (parallelogram τ \ {c}) := fun z hz => by
    have hz' : z - c ≠ 0 := sub_ne_zero.2 hz.2
    have e1 := sub_smul_dslope f c z
    have e2 := sub_smul_dslope (dslope f c) c z
    simp only [smul_eq_mul] at e1 e2
    simp only
    field_simp
    linear_combination -e1 - (z - c) * e2
  have h3 : ContinuousOn (fun z => dslope (dslope f c) c z + dslope f c c * (z - c)⁻¹)
      (parallelogram τ \ {c}) := h2'.add (hinv.const_mul _)
  rw [boundaryIntegral_congr hτ e, boundaryIntegral_add_mul hτ _ h3 hsq,
    boundaryIntegral_add_mul hτ _ h2' hinv, boundaryIntegral_eq_zero h2,
    boundaryIntegral_inv hτ, boundaryIntegral_inv_sq hτ, dslope_same]
  ring

end FurtherTheorems.StateIntegral

end
