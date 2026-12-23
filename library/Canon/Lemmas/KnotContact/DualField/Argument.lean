/-
The crossings of a plane map of the half plane are counted along the boundary.
-/
import Canon.Lemmas.KnotContact.DualField.Crossings
import Canon.Lemmas.KnotContact.WeightUnique
import Mathlib.Topology.ExtendFrom

/-!
# The argument principle on the half plane

A continuous map of the closed half plane without finitely many real points to the complex numbers
has crossings as its zeros.  Near the missing points, and far away, it is near the exponential of a
function of the angle.  The turns by which a logarithm along the boundary misses these functions add
up to the number of crossings, counted with signs.

## Main results

* `KnotContact.sum_turns_eq`
-/

open Set Filter Topology Complex ComplexConjugate
open scoped Real

noncomputable section

namespace KnotContact

/-- The argument is continuous on the half plane without the origin. -/
theorem continuousOn_arg_upperHalf : ContinuousOn arg (upperHalf \ {0}) := by
  rintro z ⟨hz, h₀⟩
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h₁ =>
      h₀ (Complex.ext h₁ h.2)) h.2).mono sdiff_subset

/-- The function `ℓ` of the angle about the real point `x`, damped far away. -/
def angular (ℓ : ℝ → ℂ) (x : ℝ) (z : ℂ) : ℂ := ((1 + ‖z - x‖)⁻¹ : ℝ) * ℓ (arg (z - x))

/-- The function `ℓ` of the angle, damped near the origin. -/
def angularFar (ℓ : ℝ → ℂ) (z : ℂ) : ℂ := ((1 + ‖z‖)⁻¹ * ‖z‖ : ℝ) * ℓ (arg z)

variable {ℓ : ℝ → ℂ} {x : ℝ}

theorem arg_mem_of_upperHalf {z : ℂ} (hz : z ∈ upperHalf) : arg z ∈ Icc 0 π :=
  ⟨arg_nonneg_iff.2 hz, arg_le_pi z⟩

theorem sub_mem_upperHalf {z : ℂ} (hz : z ∈ upperHalf) (x : ℝ) : z - x ∈ upperHalf := by
  simpa [upperHalf] using hz

theorem continuousOn_angular (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    ContinuousOn (angular ℓ x) (upperHalf \ {(x : ℂ)}) := by
  refine ContinuousOn.mul (Continuous.continuousOn ?_) (hℓ.comp (continuousOn_arg_upperHalf.comp
    (by fun_prop) fun z hz => ⟨sub_mem_upperHalf hz.1 x, fun h => hz.2 (sub_eq_zero.1 h)⟩)
      fun z hz => arg_mem_of_upperHalf (sub_mem_upperHalf hz.1 x))
  exact continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun z => by positivity)

theorem exists_bound_angle (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    ∃ M, ∀ z ∈ upperHalf, ‖ℓ (arg z)‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hℓ
  exact ⟨M, fun z hz => hM _ (arg_mem_of_upperHalf hz)⟩

theorem continuousOn_angularFar (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    ContinuousOn (angularFar ℓ) upperHalf := by
  have hc : Continuous fun z : ℂ => (((1 + ‖z‖)⁻¹ * ‖z‖ : ℝ) : ℂ) := continuous_ofReal.comp
    ((Continuous.inv₀ (by fun_prop) fun z => by positivity).mul continuous_norm)
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    obtain ⟨M, hM⟩ := exists_bound_angle hℓ
    have h1 : angularFar ℓ 0 = 0 := by simp [angularFar]
    rw [ContinuousWithinAt, h1]
    refine squeeze_zero_norm' (a := fun z : ℂ => ‖(((1 + ‖z‖)⁻¹ * ‖z‖ : ℝ) : ℂ)‖ * M) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [angularFar, norm_mul]
      exact mul_le_mul_of_nonneg_left (hM v hv) (norm_nonneg _)
    · have := (hc.norm.mul_const M).tendsto 0
      simp only [norm_zero, mul_zero, ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  · refine ContinuousWithinAt.mul hc.continuousWithinAt ?_
    have h1 := (continuousOn_arg_upperHalf z ⟨hz, h0⟩)
    have h2 : upperHalf \ {0} ∈ 𝓝[upperHalf] z :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0))
    exact (hℓ _ (arg_mem_of_upperHalf hz)).comp (h1.mono_of_mem_nhdsWithin h2)
      fun v hv => arg_mem_of_upperHalf hv

/-- Near the point `x` the damped function is near `ℓ`. -/
theorem tendsto_angular_sub (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    Tendsto (fun z => angular ℓ x z - ℓ (arg (z - x))) (𝓝[upperHalf \ {(x : ℂ)}] x) (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound_angle hℓ
  have hc : Continuous fun z : ℂ => (((1 + ‖z - x‖)⁻¹ - 1 : ℝ) : ℂ) := continuous_ofReal.comp
    ((Continuous.inv₀ (by fun_prop) fun z => by positivity).sub continuous_const)
  refine squeeze_zero_norm' (a := fun z : ℂ => ‖(((1 + ‖z - x‖)⁻¹ - 1 : ℝ) : ℂ)‖ * M) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have e : angular ℓ x v - ℓ (arg (v - x)) =
        (((1 + ‖v - x‖)⁻¹ - 1 : ℝ) : ℂ) * ℓ (arg (v - x)) := by
      rw [angular]
      push_cast
      ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (sub_mem_upperHalf hv.1 x)) (norm_nonneg _)
  · have := (hc.norm.mul_const M).tendsto x
    simp only [sub_self, norm_zero, add_zero, inv_one, ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_norm_farEnd (x : ℂ) : Tendsto (fun z => ‖z - x‖) farEnd atTop := by
  refine (tendsto_atTop.2 fun R => ?_ : Tendsto (fun z : ℂ => ‖z - x‖) farEnd atTop)
  filter_upwards [eventually_far (R + ‖x‖)] with z hz
  linarith [norm_sub_norm_le z x, hz.2]

/-- Far away the damped function is small. -/
theorem tendsto_angular_farEnd (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    Tendsto (angular ℓ x) farEnd (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound_angle hℓ
  refine squeeze_zero_norm' (a := fun z : ℂ => (1 + ‖z - x‖)⁻¹ * M) ?_ ?_
  · filter_upwards [eventually_far 0] with z hz
    rw [angular, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ (sub_mem_upperHalf hz.1 x)) (by positivity)
  · simpa using (tendsto_atTop_add_const_left _ 1
      (tendsto_norm_farEnd x)).inv_tendsto_atTop.mul_const M

/-- Far away the other damped function is near `ℓ`. -/
theorem tendsto_angularFar_sub (hℓ : ContinuousOn ℓ (Icc 0 π)) :
    Tendsto (fun z => angularFar ℓ z - ℓ (arg z)) farEnd (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound_angle hℓ
  refine squeeze_zero_norm' (a := fun z : ℂ => (1 + ‖z - 0‖)⁻¹ * M) ?_ ?_
  · filter_upwards [eventually_far 0] with z hz
    have e : angularFar ℓ z - ℓ (arg z) = -((((1 + ‖z - 0‖)⁻¹ : ℝ) : ℂ) * ℓ (arg z)) := by
      have h1 : (1 + (‖z‖ : ℂ)) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_add]
        exact ofReal_ne_zero.2 (by positivity)
      rw [angularFar, sub_zero]
      push_cast
      field_simp
      ring
    rw [e, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ hz.1) (by positivity)
  · simpa using (tendsto_atTop_add_const_left _ 1
      (tendsto_norm_farEnd 0)).inv_tendsto_atTop.mul_const M

/-- A logarithm of the factor of a crossing on the real line. -/
def crossingLog (b : Bool) (z₀ : ℂ) (t : ℝ) : ℂ :=
  (bif b then 1 else -1) * (2 * arg (t - z₀) * I)

theorem exp_crossingLog (b : Bool) {z₀ : ℂ} (h₀ : 0 < z₀.im) (t : ℝ) :
    exp (crossingLog b z₀ t) = crossingFactor b z₀ t := by
  have h1 : (t - z₀ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : (t - z₀) / (t - conj z₀) = exp (2 * arg (t - z₀) * I) := by
    have h3 : (t - conj z₀ : ℂ) = conj (t - z₀) := by simp
    have h4 : conj (t - z₀ : ℂ) = ‖(t - z₀ : ℂ)‖ * exp (-(arg (t - z₀) * I)) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (t - z₀)]
      rw [map_mul, conj_ofReal, ← exp_conj]
      simp
    rw [h3, div_eq_iff ((map_ne_zero _).2 h1), h4, mul_left_comm, ← exp_add]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (t - z₀)]
    congr 2
    ring
  cases b
  · rw [crossingFactor, conjIf, cond_false, h2, ← exp_conj, crossingLog]
    simp [Complex.conj_ofNat]
  · rw [crossingFactor, conjIf, cond_true, h2, crossingLog, cond_true, one_mul]

theorem continuous_crossingLog (b : Bool) {z₀ : ℂ} (h₀ : 0 < z₀.im) :
    Continuous (crossingLog b z₀) := by
  have h1 : Continuous fun t : ℝ => arg (t - z₀) := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_arg (Or.inr (by simp [h₀.ne']))).comp (f := fun t : ℝ => (t - z₀ : ℂ))
      (by fun_prop)
  unfold crossingLog
  fun_prop

theorem tendsto_im_div_norm (z₀ : ℂ) {F : Filter ℝ} (hF : Tendsto (fun t : ℝ => |t|) F atTop) :
    Tendsto (fun t : ℝ => z₀.im / ‖(t - z₀ : ℂ)‖) F (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop.2 fun R => ?_)
  filter_upwards [hF.eventually_ge_atTop (R + ‖z₀‖)] with t ht
  have := norm_sub_norm_le (t : ℂ) z₀
  rw [norm_real, Real.norm_eq_abs] at this
  linarith

theorem tendsto_crossingLog_atTop (b : Bool) (z₀ : ℂ) :
    Tendsto (crossingLog b z₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => arg (t - z₀)) atTop (𝓝 0) := by
    have h2 := (Real.continuous_arcsin.tendsto 0).comp
      ((tendsto_im_div_norm z₀ tendsto_abs_atTop_atTop).neg.trans (by simp))
    rw [Real.arcsin_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop z₀.re] with t ht
    rw [arg, if_pos (by simpa using ht)]
    simp [neg_div]
  have h3 := ((continuous_ofReal.tendsto 0).comp h1).const_mul 2 |>.mul_const I |>.const_mul
    (bif b then 1 else -1 : ℂ)
  unfold crossingLog
  simpa using h3

theorem tendsto_crossingLog_atBot (b : Bool) {z₀ : ℂ} (h₀ : 0 < z₀.im) :
    Tendsto (crossingLog b z₀) atBot (𝓝 (-((bif b then 1 else -1) * (2 * π * I)))) := by
  have h1 : Tendsto (fun t : ℝ => arg (t - z₀)) atBot (𝓝 (-π)) := by
    have h2 := ((Real.continuous_arcsin.tendsto 0).comp
      (tendsto_im_div_norm z₀ tendsto_abs_atBot_atTop)).sub_const π
    rw [Real.arcsin_zero, zero_sub] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot z₀.re] with t ht
    rw [arg, if_neg (by simpa using ht), if_neg (by simpa using h₀)]
    simp
  have h3 := ((continuous_ofReal.tendsto (-π)).comp h1).const_mul 2 |>.mul_const I |>.const_mul
    (bif b then 1 else -1 : ℂ)
  rw [show -((bif b then 1 else -1) * (2 * π * I)) =
    (bif b then 1 else -1 : ℂ) * (2 * ((-π : ℝ) : ℂ) * I) by push_cast; ring]
  exact h3

theorem tendsto_crossingFactor_farEnd (b : Bool) (z₀ : ℂ) :
    Tendsto (crossingFactor b z₀) farEnd (𝓝 1) := by
  have h1 : Tendsto (fun z => (z - z₀) / (z - conj z₀)) farEnd (𝓝 1) := by
    have h2 : Tendsto (fun z => (conj z₀ - z₀) / (z - conj z₀)) farEnd (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simp only [norm_div]
      exact tendsto_const_nhds.div_atTop (tendsto_norm_farEnd _)
    have h3 := h2.const_add 1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_far ‖conj z₀‖] with z hz
    have h4 : z - conj z₀ ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at hz
      exact hz.2.false
    rw [eq_div_iff h4, add_mul, div_mul_cancel₀ _ h4]
    ring
  have h4 := ((continuous_conjIf b).tendsto 1).comp h1
  have h5 : conjIf b 1 = 1 := by cases b <;> simp [conjIf]
  rwa [h5] at h4

theorem upperHalf_subset_closure {k : ℕ} (x : Fin k → ℝ) :
    upperHalf ⊆ closure (puncturedHalf x) := fun z (hz : 0 ≤ z.im) => by
  have h1 : Tendsto (fun ε : ℝ => z + ε * I) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun ε : ℝ => z + ε * I) (𝓝 0) (𝓝 (z + (0 : ℝ) * I)) :=
      (by fun_prop : Continuous fun ε : ℝ => z + ε * I).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine ⟨by simp; linarith, fun i h => ?_⟩
  have := congrArg im h
  simp at this
  linarith

theorem arg_ofReal_sub {t x : ℝ} : (x < t → arg (t - x : ℂ) = 0) ∧ (t < x → arg (t - x : ℂ) = π) :=
  ⟨fun h => by rw [← ofReal_sub, arg_ofReal_of_nonneg (sub_pos.2 h).le],
    fun h => by rw [← ofReal_sub, arg_ofReal_of_neg (sub_neg.2 h)]⟩

/-- The sum of the damped functions along the line near one of the points. -/
theorem tendsto_sum_angular {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x)
    {ℓ : Fin k → ℝ → ℂ} (hℓ : ∀ i, ContinuousOn (ℓ i) (Icc 0 π)) (i : Fin k) {F : Filter ℝ} {θ : ℝ}
    (hF : F ≤ 𝓝 (x i)) (hθ : ∀ᶠ t : ℝ in F, t ≠ x i ∧ arg (t - x i : ℂ) = θ) :
    Tendsto (fun t : ℝ => ∑ j, angular (ℓ j) (x j) t) F
      (𝓝 ((∑ j, if j = i then 0 else angular (ℓ j) (x j) (x i)) + ℓ i θ)) := by
  have h1 : ∀ j, Tendsto (fun t : ℝ => angular (ℓ j) (x j) t) F
      (𝓝 ((if j = i then 0 else angular (ℓ j) (x j) (x i)) + if j = i then ℓ i θ else 0)) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [if_true, zero_add]
      have h2 : Tendsto (fun t : ℝ => (t : ℂ)) F (𝓝[upperHalf \ {(x j : ℂ)}] (x j)) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto _).mono_left hF,
          hθ.mono fun t ht => ⟨by simp [upperHalf], fun h => ht.1 (ofReal_injective h)⟩⟩
      have h3 := ((tendsto_angular_sub (hℓ j)).comp h2).add_const (ℓ j θ)
      rw [zero_add] at h3
      refine h3.congr' (hθ.mono fun t ht => ?_)
      simp [ht.2]
    · simp only [if_neg hj, add_zero]
      have h2 : ContinuousWithinAt (angular (ℓ j) (x j)) (upperHalf \ {(x j : ℂ)}) (x i) :=
        continuousOn_angular (hℓ j) _ ⟨by simp [upperHalf], fun h =>
          hj (hx (ofReal_injective h)).symm⟩
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_ofReal.tendsto _).mono_left hF, ?_⟩)
      filter_upwards [hF (isOpen_ne.mem_nhds (hx.ne hj.symm))] with t ht
      exact ⟨by simp [upperHalf], fun h => ht (ofReal_injective h)⟩
  have h2 := tendsto_finsetSum Finset.univ fun j _ => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)] at h2
  exact h2

theorem tendsto_div_exp {F : Filter ℂ} {h h' P μ E : ℂ → ℂ} {e p : ℂ}
    (hP : ∀ᶠ z in F, h' z * P z = h z) (h1 : Tendsto (fun z => h z / exp (μ z)) F (𝓝 1))
    (h2 : Tendsto (fun z => E z - μ z) F (𝓝 e)) (h3 : Tendsto P F (𝓝 p)) (hp : p ≠ 0) :
    Tendsto (fun z => h' z / exp (E z)) F (𝓝 (exp (-e) / p)) := by
  have h4 := (h1.mul h2.neg.cexp).div h3 hp
  rw [one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [hP, h3.eventually_ne hp] with z hz hz'
  rw [Pi.div_apply, ← hz, neg_sub, exp_sub]
  field_simp

/-- Without its crossings and the functions of the angles a map of the half plane has a continuous
logarithm. -/
theorem exists_log_crossingFree {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) {h : ℂ → ℂ}
    (hh : ContinuousOn h (puncturedHalf x)) {Z : Finset ℂ} {b : ℂ → Bool}
    (hZ : ∀ z ∈ Z, 0 < z.im ∧ CrossesZero h z (b z)) (h0 : ∀ z ∈ puncturedHalf x, h z = 0 → z ∈ Z)
    {ℓ : Fin k → ℝ → ℂ} {ℓ' : ℝ → ℂ} (hℓ : ∀ i, ContinuousOn (ℓ i) (Icc 0 π))
    (hℓ' : ContinuousOn ℓ' (Icc 0 π))
    (hnear : ∀ i, Tendsto (fun z => h z / exp (ℓ i (arg (z - x i))))
      (𝓝[upperHalf \ {(x i : ℂ)}] (x i)) (𝓝 1))
    (hfar : Tendsto (fun z => h z / exp (ℓ' (arg z))) farEnd (𝓝 1)) :
    ∃ (L : ℂ → ℂ) (L₀ : ℂ), Continuous L ∧ Tendsto L farEnd (𝓝 L₀) ∧ ∀ t : ℝ, (∀ i, t ≠ x i) →
      exp (L t + ((∑ i, angular (ℓ i) (x i) t) + angularFar ℓ' t)) *
        ∏ z ∈ Z, crossingFactor (b z) z t = h t := by
  obtain ⟨r, hr, hrZ⟩ : ∃ r > 0, ∀ z ∈ Z, 2 * r ≤ z.im := by
    obtain ⟨r, h1, hr⟩ := (((eventually_all_finset Z).2 fun z hz => mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (half_pos (hZ z hz).1))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr, fun z hz => by linarith [show r < z.im / 2 from h1 z hz]⟩
  have hsub : ∀ i, puncturedHalf x ⊆ upperHalf \ {(x i : ℂ)} := fun i z hz => ⟨hz.1, hz.2 i⟩
  have hU : ∀ z ∈ Z, puncturedHalf x ∈ 𝓝 z := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds (hZ z hz).1] with v hv
    refine ⟨le_of_lt hv, fun i h => ?_⟩
    rw [h] at hv
    simp at hv
  obtain ⟨h', hh', h'0, h'e⟩ := exists_crossingFree (U := puncturedHalf x) (fun z hz => hz.1) hr Z
    hh (fun z hz => ⟨(hZ z hz).1, hU z hz, (hZ z hz).2⟩) h0
  set E : ℂ → ℂ := fun z => (∑ i, angular (ℓ i) (x i) z) + angularFar ℓ' z with hE
  have hEc : ContinuousOn E (puncturedHalf x) :=
    (continuousOn_finsetSum _ fun i _ => (continuousOn_angular (hℓ i)).mono (hsub i)).add
      ((continuousOn_angularFar hℓ').mono fun z hz => hz.1)
  set g : ℂ → ℂ := fun z => h' z / exp (E z) with hg
  have hgc : ContinuousOn g (puncturedHalf x) := hh'.div hEc.cexp fun z _ => exp_ne_zero _
  have hdist : ∀ z : ℂ, z.im ≤ r → ∀ z₀ ∈ Z, r ≤ ‖z - z₀‖ := fun z hz z₀ h₀ => by
    have h1 := (abs_le.1 (abs_im_le_norm (z - z₀))).1
    rw [sub_im] at h1
    linarith [hrZ z₀ h₀]
  have hprod : ∀ t : ℝ, ContinuousAt (fun z => ∏ z₀ ∈ Z, crossingFactor (b z₀) z₀ z) t ∧
      ∏ z₀ ∈ Z, crossingFactor (b z₀) z₀ t ≠ 0 := fun t =>
    ⟨tendsto_finsetProd _ fun z₀ h₀ => continuousAt_crossingFactor (hZ z₀ h₀).1 (by simp),
      Finset.prod_ne_zero_iff.2 fun z₀ h₀ => crossingFactor_ne_zero (hZ z₀ h₀).1 (by simp)
        fun h => by have := (hZ z₀ h₀).1; rw [← h] at this; simp at this⟩
  have hgx : ∀ i, ∃ c ≠ 0, Tendsto g (𝓝[puncturedHalf x] (x i)) (𝓝 c) := fun i => by
    have hle : 𝓝[puncturedHalf x] (x i : ℂ) ≤ 𝓝[upperHalf \ {(x i : ℂ)}] (x i : ℂ) :=
      nhdsWithin_mono _ (hsub i)
    have h1 : Tendsto (fun z => (∑ j ∈ Finset.univ.erase i, angular (ℓ j) (x j) z) +
        angularFar ℓ' z) (𝓝[puncturedHalf x] (x i)) (𝓝 ((∑ j ∈ Finset.univ.erase i,
          angular (ℓ j) (x j) (x i)) + angularFar ℓ' (x i))) := by
      have hi : (x i : ℂ) ∈ upperHalf := by simp [upperHalf]
      refine (tendsto_finsetSum _ fun j hj => ?_).add
        ((continuousOn_angularFar hℓ' _ hi).mono fun z hz => hz.1)
      exact (continuousOn_angular (hℓ j) (x i) ⟨hi, fun h =>
        Finset.ne_of_mem_erase hj (hx (ofReal_injective h)).symm⟩).mono (hsub j)
    refine ⟨_, ?_, tendsto_div_exp ?_ ((hnear i).mono_left hle)
      (e := 0 + ((∑ j ∈ Finset.univ.erase i, angular (ℓ j) (x j) (x i)) + angularFar ℓ' (x i)))
      ((((tendsto_angular_sub (hℓ i)).mono_left hle).add h1).congr fun z => ?_)
      ((hprod (x i)).1.tendsto.mono_left nhdsWithin_le_nhds) (hprod (x i)).2⟩
    · exact div_ne_zero (exp_ne_zero _) (hprod (x i)).2
    · have h2 : ∀ᶠ z : ℂ in 𝓝 (x i : ℂ), z.im < r :=
        continuous_im.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with z hz hz'
      exact h'e z hz (hdist z (le_of_lt hz'))
    · have h2 := Finset.add_sum_erase _ (fun j => angular (ℓ j) (x j) z) (Finset.mem_univ i)
      beta_reduce at h2
      simp only [hE, ← h2]
      ring
  have hUfar : ∀ᶠ z in farEnd, z ∈ puncturedHalf x := by
    filter_upwards [eventually_all.2 fun i => eventually_far ‖(x i : ℂ)‖, eventually_far 0]
      with z hz hz'
    exact ⟨hz'.1, fun i h => by simpa [h] using (hz i).2⟩
  have hgfar : Tendsto g farEnd (𝓝 1) := by
    have h1 : Tendsto (fun z => E z - ℓ' (arg z)) farEnd (𝓝 0) := by
      have h2 := (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_angular_farEnd (x := x i) (hℓ i)).add (tendsto_angularFar_sub hℓ')
      rw [Finset.sum_const_zero, add_zero] at h2
      exact h2.congr fun z => by rw [hE]; ring
    have h3 := tendsto_finsetProd Z fun z₀ _ => tendsto_crossingFactor_farEnd (b z₀) z₀
    rw [Finset.prod_const_one] at h3
    have h4 := tendsto_div_exp (h' := h') ?_ hfar h1 h3 one_ne_zero
    · simpa using h4
    · filter_upwards [hUfar, (eventually_all_finset Z).2 fun z₀ _ => eventually_far (r + ‖z₀‖)]
        with z hz hz'
      refine h'e z hz fun z₀ h₀ => ?_
      linarith [(hz' z₀ h₀).2, norm_sub_norm_le z z₀]
  set f := extendFrom (puncturedHalf x) g with hf
  have hfg : ∀ z ∈ puncturedHalf x, f z = g z := extendFrom_extends hgc
  have hex : ∀ z ∈ upperHalf, (∃ i, z = x i) ∨ z ∈ puncturedHalf x := fun z hz => by
    by_cases h : ∃ i, z = x i
    exacts [Or.inl h, Or.inr ⟨hz, not_exists.1 h⟩]
  have hfc : ContinuousOn f upperHalf :=
    continuousOn_extendFrom (upperHalf_subset_closure x) fun z hz => by
      rcases hex z hz with ⟨i, rfl⟩ | h
      · obtain ⟨c, -, hc⟩ := hgx i
        exact ⟨c, hc⟩
      · exact ⟨_, hgc z h⟩
  have hf0 : ∀ z ∈ upperHalf, f z ≠ 0 := fun z hz => by
    rcases hex z hz with ⟨i, rfl⟩ | h
    · obtain ⟨c, hc0, hc⟩ := hgx i
      rwa [hf, extendFrom_eq (upperHalf_subset_closure x hz) hc]
    · rw [hfg z h]
      exact div_ne_zero (h'0 z h) (exp_ne_zero _)
  have hffar : Tendsto f farEnd (𝓝 1) := hgfar.congr' (hUfar.mono fun z hz => (hfg z hz).symm)
  obtain ⟨L, L₀, hL, hL₀, hLf⟩ := exists_angle hfc hf0 hffar one_ne_zero
  refine ⟨L, L₀, hL, hL₀, fun t ht => ?_⟩
  have htU : (t : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => ht i (ofReal_injective h)⟩
  rw [← h'e t htU (hdist t (by simpa using hr.le)), exp_add, hLf t htU.1, hfg t htU]
  exact congrArg (· * _) (div_mul_cancel₀ _ (exp_ne_zero (E t)))

/-- **The turns along the boundary count the crossings.** -/
theorem sum_turns_eq {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) {h : ℂ → ℂ}
    (hh : ContinuousOn h (puncturedHalf x)) {Z : Finset ℂ} {b : ℂ → Bool}
    (hZ : ∀ z ∈ Z, 0 < z.im ∧ CrossesZero h z (b z)) (h0 : ∀ z ∈ puncturedHalf x, h z = 0 → z ∈ Z)
    {ℓ : Fin k → ℝ → ℂ} {ℓ' : ℝ → ℂ} (hℓ : ∀ i, ContinuousOn (ℓ i) (Icc 0 π))
    (hℓ' : ContinuousOn ℓ' (Icc 0 π))
    (hnear : ∀ i, Tendsto (fun z => h z / exp (ℓ i (arg (z - x i))))
      (𝓝[upperHalf \ {(x i : ℂ)}] (x i)) (𝓝 1))
    (hfar : Tendsto (fun z => h z / exp (ℓ' (arg z))) farEnd (𝓝 1))
    {φ : ℝ → ℂ} (hφ : ∀ t, (∀ i, t ≠ x i) → ContinuousAt φ t ∧ exp (φ t) = h t)
    {m : Fin k → ℤ} {m' : ℤ} (hbot : Tendsto φ atBot (𝓝 (ℓ' π)))
    (htop : Tendsto φ atTop (𝓝 (ℓ' 0 + m' * (2 * π * I))))
    (hleft : ∀ i, Tendsto φ (𝓝[<] x i) (𝓝 (ℓ i π + m i * (2 * π * I))))
    (hright : ∀ i, Tendsto φ (𝓝[>] x i) (𝓝 (ℓ i 0))) :
    m' + ∑ i, m i = ∑ z ∈ Z, (bif b z then 1 else -1) := by
  obtain ⟨L, L₀, hL, hL₀, hLh⟩ :=
    exists_log_crossingFree hx.injective hh hZ h0 hℓ hℓ' hnear hfar
  set H : ℝ → ℂ := fun t => L t + ((∑ i, angular (ℓ i) (x i) t) + angularFar ℓ' t) +
    ∑ z ∈ Z, crossingLog (b z) z t with hH
  have hHh : ∀ t : ℝ, (∀ i, t ≠ x i) → exp (H t) = h t := fun t ht => by
    rw [hH, exp_add, exp_sum, ← hLh t ht]
    exact congrArg _ (Finset.prod_congr rfl fun z hz => exp_crossingLog _ (hZ z hz).1 t)
  set G : ℝ → ℝ := fun t => (H t - φ t).im / (2 * π) with hG
  have hlim : ∀ {F : Filter ℝ} {a c : ℂ}, Tendsto H F (𝓝 a) → Tendsto φ F (𝓝 c) →
      Tendsto G F (𝓝 ((a - c).im / (2 * π))) := fun h1 h2 =>
    ((continuous_im.tendsto _).comp (h1.sub h2)).div_const _
  have hfarH : ∀ (F : Filter ℝ) (θ : ℝ) (c : Bool → ℂ), Tendsto ((↑) : ℝ → ℂ) F farEnd →
      (∀ᶠ t : ℝ in F, arg (t : ℂ) = θ) →
      (∀ z ∈ Z, Tendsto (crossingLog (b z) z) F (𝓝 (c (b z)))) →
      Tendsto H F (𝓝 (L₀ + (0 + ℓ' θ) + ∑ z ∈ Z, c (b z))) := fun F θ c hF hθ hc => by
    refine ((hL₀.comp hF).add (Tendsto.add ?_ ?_)).add (tendsto_finsetSum _ hc)
    · have h1 := tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_angular_farEnd (x := x i) (hℓ i)).comp hF
      rwa [Finset.sum_const_zero] at h1
    · have h1 := ((tendsto_angularFar_sub hℓ').comp hF).add_const (ℓ' θ)
      rw [zero_add] at h1
      exact h1.congr' (hθ.mono fun t ht => by simp [ht])
  have hside : ∀ (i : Fin k) {F : Filter ℝ} (θ : ℝ), F ≤ 𝓝 (x i) →
      (∀ᶠ t : ℝ in F, t ≠ x i ∧ arg (t - x i : ℂ) = θ) → Tendsto H F (𝓝 (L (x i) +
        ((∑ j, if j = i then 0 else angular (ℓ j) (x j) (x i)) + ℓ i θ + angularFar ℓ' (x i)) +
          ∑ z ∈ Z, crossingLog (b z) z (x i))) := fun i F θ hF hθ => by
    refine (((hL.comp continuous_ofReal).tendsto _).mono_left hF).add
      ((tendsto_sum_angular hx.injective hℓ i hF hθ).add ?_) |>.add
        (tendsto_finsetSum _ fun z hz =>
          ((continuous_crossingLog (b z) (hZ z hz).1).tendsto _).mono_left hF)
    exact ((((continuousOn_angularFar hℓ').comp_continuous continuous_ofReal fun t => by
      simp [upperHalf]).tendsto _).mono_left hF)
  have key := total_eq_jumps hx (G := G) (fun t ht => ?_)
    (hlim (hfarH atTop 0 (fun _ => 0) tendsto_ofReal_farEnd.1 ?_ fun z _ =>
      tendsto_crossingLog_atTop _ _) htop)
    (hlim (hfarH atBot π (fun a => -((bif a then 1 else -1) * (2 * π * I)))
      tendsto_ofReal_farEnd.2 ?_ fun z hz => tendsto_crossingLog_atBot _ (hZ z hz).1) hbot)
    fun i => ⟨hlim (hside i π nhdsWithin_le_nhds ?_) (hleft i),
      hlim (hside i 0 nhdsWithin_le_nhds ?_) (hright i)⟩
  · have hm : ∀ n : ℤ, ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := fun n => by simp
    have hn : (∑ z ∈ Z, -((bif b z then 1 else -1 : ℂ) * (2 * π * I))).im =
        -((∑ z ∈ Z, (bif b z then 1 else -1) : ℤ) * (2 * π)) := by
      rw [← hm, ← neg_im, Finset.sum_neg_distrib, Int.cast_sum, Finset.sum_mul]
      exact congrArg (fun c : ℂ => (-c).im) (Finset.sum_congr rfl fun z _ => by
        cases b z <;> simp)
    have h1 : ∀ i, ∀ a c d e f g : ℝ, (a + (c + d + e) + f - d - (a + (c + g + e) + f -
        (g + m i * (2 * π)))) / (2 * π) = m i := fun i a c d e f g => by
      field_simp
      ring
    simp only [Finset.sum_const_zero, sub_im, add_im, hn, hm, zero_im, ← sub_div] at key
    simp only [h1, ← Int.cast_sum] at key
    rw [div_eq_iff (by positivity)] at key
    have h2 : ((∑ z ∈ Z, (bif b z then 1 else -1) : ℤ) : ℝ) = (m' : ℝ) + (∑ i, m i : ℤ) :=
      mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) (by linarith)
    exact_mod_cast h2.symm
  · obtain ⟨h1, h2⟩ := hφ t ht
    have hE : ContinuousAt (fun t : ℝ => ∑ i, angular (ℓ i) (x i) t) t :=
      tendsto_finsetSum _ fun i _ => ((continuousOn_angular (hℓ i)).comp
        continuous_ofReal.continuousOn fun s (hs : s ≠ x i) => ⟨by simp [upperHalf], fun h =>
          hs (ofReal_injective h)⟩).continuousAt (isOpen_ne.mem_nhds (ht i))
    have hE' : ContinuousAt (fun t : ℝ => angularFar ℓ' t) t :=
      ((continuousOn_angularFar hℓ').comp_continuous continuous_ofReal fun t => by
        simp [upperHalf]).continuousAt
    refine ⟨hlim (((hL.comp continuous_ofReal).continuousAt.add (hE.add hE')).add
      (tendsto_finsetSum _ fun z hz =>
        (continuous_crossingLog (b z) (hZ z hz).1).tendsto _)) h1, ?_⟩
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hHh t ht).trans h2.symm)
    exact ⟨n, by simp [hG, hn, Real.pi_ne_zero]⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact arg_ofReal_of_nonneg ht
  · filter_upwards [eventually_lt_atBot 0] with t ht
    exact arg_ofReal_of_neg ht
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < x i)
    exact ⟨ht.ne, arg_ofReal_sub.2 ht⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : x i < t)
    exact ⟨ht.ne', arg_ofReal_sub.1 ht⟩

/-- Near a crossing there is no other zero. -/
theorem CrossesZero.eventually_ne_zero {h : ℂ → ℂ} {z₀ : ℂ} {b : Bool} (hh : CrossesZero h z₀ b) :
    ∀ᶠ z in 𝓝[≠] z₀, h z ≠ 0 := by
  obtain ⟨c, -, κ, -, H⟩ := hh
  filter_upwards [H] with z hz h0
  simp [h0] at hz

/-- **The number of crossings**, if all zeros are crossings. -/
theorem exists_sum_turns_eq {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) {h : ℂ → ℂ}
    (hh : ContinuousOn h (puncturedHalf x)) {b : ℂ → Bool}
    (hc : ∀ z : ℂ, 0 < z.im → h z = 0 → CrossesZero h z (b z))
    {ℓ : Fin k → ℝ → ℂ} {ℓ' : ℝ → ℂ} (hℓ : ∀ i, ContinuousOn (ℓ i) (Icc 0 π))
    (hℓ' : ContinuousOn ℓ' (Icc 0 π))
    (hnear : ∀ i, Tendsto (fun z => h z / exp (ℓ i (arg (z - x i))))
      (𝓝[upperHalf \ {(x i : ℂ)}] (x i)) (𝓝 1))
    (hfar : Tendsto (fun z => h z / exp (ℓ' (arg z))) farEnd (𝓝 1))
    {φ : ℝ → ℂ} (hφ : ∀ t, (∀ i, t ≠ x i) → ContinuousAt φ t ∧ exp (φ t) = h t)
    {m : Fin k → ℤ} {m' : ℤ} (hbot : Tendsto φ atBot (𝓝 (ℓ' π)))
    (htop : Tendsto φ atTop (𝓝 (ℓ' 0 + m' * (2 * π * I))))
    (hleft : ∀ i, Tendsto φ (𝓝[<] x i) (𝓝 (ℓ i π + m i * (2 * π * I))))
    (hright : ∀ i, Tendsto φ (𝓝[>] x i) (𝓝 (ℓ i 0))) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ 0 < z.im ∧ h z = 0) ∧
      m' + ∑ i, m i = ∑ z ∈ Z, (bif b z then 1 else -1) := by
  have hpos : ∀ z ∈ puncturedHalf x, h z = 0 → 0 < z.im := fun z hz h0 => by
    refine lt_of_le_of_ne hz.1 fun h1 => ?_
    have h2 : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [h1]
    have h3 := (hφ z.re fun i h => hz.2 i (by rw [← h2, h])).2
    rw [h2, h0] at h3
    exact exp_ne_zero _ h3
  have hmem : ∀ z : ℂ, 0 < z.im → z ∈ puncturedHalf x := fun z hz =>
    ⟨hz.le, fun i h => by simp [h] at hz⟩
  have hfin : {z : ℂ | 0 < z.im ∧ h z = 0}.Finite := by
    by_contra hinf
    have h1 : ∀ᶠ z in farEnd, h z ≠ 0 := by
      filter_upwards [hfar.eventually_ne one_ne_zero] with z hz h0
      simp [h0] at hz
    rw [farEnd, eventually_inf_principal, ← Metric.cobounded_eq_cocompact,
      (Metric.hasBasis_cobounded_compl_closedBall 0).eventually_iff] at h1
    obtain ⟨R, -, hR⟩ := h1
    have hup : IsClosed upperHalf := isClosed_le continuous_const continuous_im
    obtain ⟨z₀, hz₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      ((isCompact_closedBall (0 : ℂ) R).inter_right hup) fun z hz => ⟨by
        by_contra h2
        exact hR h2 hz.1.le hz.2, hz.1.le⟩
    have hne : ∀ {A : Set ℂ}, {z₀}ᶜ ∩ {z : ℂ | 0 < z.im ∧ h z = 0} ⊆ A →
        ¬ ∀ᶠ z in 𝓝[A] z₀, h z ≠ 0 := fun hA hev => by
      have : (𝓝[{z₀}ᶜ ∩ {z : ℂ | 0 < z.im ∧ h z = 0}] z₀).NeBot := by
        rw [nhdsWithin_inter']
        exact hacc
      obtain ⟨z, h2, h3⟩ := ((hev.filter_mono (nhdsWithin_mono _ hA)).and
        self_mem_nhdsWithin).exists
      exact h2 h3.2.2
    by_cases h2 : ∃ i, z₀ = x i
    · obtain ⟨i, rfl⟩ := h2
      refine hne (A := upperHalf \ {(x i : ℂ)}) (fun z hz => ⟨hz.2.1.le, hz.1⟩) ?_
      filter_upwards [(hnear i).eventually_ne one_ne_zero] with z hz h0
      simp [h0] at hz
    · have h3 : z₀ ∈ puncturedHalf x := ⟨hz₀.2, not_exists.1 h2⟩
      by_cases h4 : h z₀ = 0
      · exact hne inter_subset_left (hc z₀ (hpos z₀ h3 h4) h4).eventually_ne_zero
      · exact hne (fun z hz => hmem z hz.2.1) ((hh z₀ h3).eventually_ne h4)
  refine ⟨hfin.toFinset, fun z => by simp, sum_turns_eq hx hh (fun z hz => ?_) (fun z hz h0 => ?_)
    hℓ hℓ' hnear hfar hφ hbot htop hleft hright⟩
  · obtain ⟨h1, h2⟩ := hfin.mem_toFinset.1 hz
    exact ⟨h1, hc z h1 h2⟩
  · exact hfin.mem_toFinset.2 ⟨hpos z hz h0, h0⟩

end KnotContact
