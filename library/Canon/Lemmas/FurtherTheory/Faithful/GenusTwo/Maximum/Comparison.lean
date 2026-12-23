/-
How the maxima of a moving function with two different weights move beside each other.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# The maxima of a moving function with two weights

Let positive functions on a compact space move in time.  If at the maxima of their products with
two weights they grow at almost the same rate, then the quotient of the two largest values hardly
moves.  So functions that concentrate on a set where the weights are different cannot move into a
set where they agree.

## Main results

* `FurtherTheory.Faithful.abs_log_sub_log_le_of_maxima`: the quotient of the two largest values.
* `FurtherTheory.Faithful.false_of_peaks`: concentrated functions do not move.
-/

open Filter Topology Set Function

noncomputable section

namespace FurtherTheory.Faithful

section Maxima

variable {X : Type*} [TopologicalSpace X] {L : Set X} {a b : ℝ} {n n' : ℝ → X → ℝ}

/-- The largest value of a continuous family of functions on a compact set is continuous. -/
theorem continuousOn_of_isGreatest (hL : IsCompact L)
    (hn : ContinuousOn (uncurry n) (Icc a b ×ˢ L)) {M : ℝ → ℝ}
    (hM : ∀ t ∈ Icc a b, IsGreatest (n t '' L) (M t)) : ContinuousOn M (Icc a b) := by
  have := isCompact_iff_compactSpace.1 hL
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (isCompact_univ (X := L)).continuous_sSup (f := fun (t : Icc a b) (x : L) => n t x)
    (hn.comp_continuous (f := fun q : Icc a b × L => ((q.1 : ℝ), (q.2 : X))) (by fun_prop)
      fun q => ⟨q.1.2, q.2.2⟩)
  refine h.congr fun t => ?_
  rw [image_univ, domRestrict_apply, ← (hM t t.2).csSup_eq, image_eq_range]

/-- The quotient of the largest values of a moving function with two weights grows slowly, if the
function grows at the maxima for the first weight hardly faster than at those for the second. -/
theorem log_sub_log_le_of_maxima (hL : IsCompact L) (hab : a ≤ b)
    (hn : ContinuousOn (uncurry n) (Icc a b ×ˢ L)) (hn' : ContinuousOn (uncurry n') (Icc a b ×ˢ L))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ L, HasDerivAt (fun t => n t x) (n' t x) t) {e₁ e₂ : X → ℝ}
    (he₁ : ContinuousOn e₁ L) (he₂ : ContinuousOn e₂ L) (he₁0 : ∀ x ∈ L, 0 < e₁ x)
    (he₂0 : ∀ x ∈ L, 0 < e₂ x) {M₁ M₂ : ℝ → ℝ}
    (hM₁ : ∀ t ∈ Icc a b, 0 < M₁ t ∧ IsGreatest ((fun x => n t x * e₁ x) '' L) (M₁ t))
    (hM₂ : ∀ t ∈ Icc a b, 0 < M₂ t ∧ IsGreatest ((fun x => n t x * e₂ x) '' L) (M₂ t)) {B : ℝ}
    (hB : ∀ t ∈ Icc a b, ∀ x₁ ∈ L, ∀ x₂ ∈ L, n t x₁ * e₁ x₁ = M₁ t → n t x₂ * e₂ x₂ = M₂ t →
      n' t x₁ / n t x₁ - n' t x₂ / n t x₂ ≤ B) :
    Real.log (M₁ b) - Real.log (M₂ b) ≤ Real.log (M₁ a) - Real.log (M₂ a) + B * (b - a) := by
  have hc₁ : ContinuousOn (uncurry fun t x => n t x * e₁ x) (Icc a b ×ˢ L) :=
    hn.mul (he₁.comp continuousOn_snd fun q hq => hq.2)
  have hc₂ : ContinuousOn (uncurry fun t x => n t x * e₂ x) (Icc a b ×ˢ L) :=
    hn.mul (he₂.comp continuousOn_snd fun q hq => hq.2)
  have hm₁ := continuousOn_of_isGreatest hL hc₁ fun t ht => (hM₁ t ht).2
  have hm₂ := continuousOn_of_isGreatest hL hc₂ fun t ht => (hM₂ t ht).2
  have hd' : ∀ t, HasDerivAt (fun t => Real.log (M₁ a) - Real.log (M₂ a) + B * (t - a)) B t :=
    fun t => ((((hasDerivAt_id t).sub_const a).const_mul B).const_add _).congr_deriv (mul_one _)
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    ((hm₁.log fun t ht => (hM₁ t ht).1.ne').sub (hm₂.log fun t ht => (hM₂ t ht).1.ne')) (by simp)
    (fun t _ => (hd' t).continuousAt.continuousWithinAt) (fun t _ => (hd' t).hasDerivWithinAt)
    (fun t₀ ht₀' r hr => ?_) (right_mem_Icc.2 hab)
  have ht₀ := Ico_subset_Icc_self ht₀'
  -- a maximum for the second weight, and the growth there
  obtain ⟨x₂, hx₂, e₂t : n t₀ x₂ * e₂ x₂ = M₂ t₀⟩ := (hM₂ t₀ ht₀).2.1
  have hp₂ : 0 < n t₀ x₂ := (mul_pos_iff_of_pos_right (he₂0 x₂ hx₂)).1 (e₂t ▸ (hM₂ t₀ ht₀).1)
  set γ := n' t₀ x₂ / n t₀ x₂ with hγ
  set c := γ + (B + r) / 2 with hc
  -- the maxima for the first weight at a time near `t₀`, and the growth there
  have key : ∀ᶠ z in 𝓝 t₀, ∀ x ∈ L, x ∈ L → z ∈ Icc a b → n z x * e₁ x = M₁ z →
      ∀ θ ∈ Icc t₀ z, 0 < n θ x ∧ n' θ x / n θ x < c := by
    refine hL.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hy₁ : n t₀ y * e₁ y = M₁ t₀
    · have hp : 0 < n t₀ y := (mul_pos_iff_of_pos_right (he₁0 y hy)).1 (hy₁ ▸ (hM₁ t₀ ht₀).1)
      have h1 := hn (t₀, y) ⟨ht₀, hy⟩
      have h2 := (hn' (t₀, y) ⟨ht₀, hy⟩).div h1 hp.ne'
      have h3 := (h1.eventually_const_lt hp).and (h2.eventually_lt_const (u := c) (by
        have := hB t₀ ht₀ y hy x₂ hx₂ hy₁ e₂t
        simp only [Pi.div_apply, uncurry_apply_pair]
        linarith))
      rw [nhdsWithin_prod_eq] at h3
      obtain ⟨P, hP, P', hP', h4⟩ := eventually_prod_iff.1 h3
      have h5 : ∀ᶠ z in 𝓝 t₀, z ∈ Icc a b → ∀ θ ∈ Icc t₀ z, P θ := by
        obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hP)
        filter_upwards [Metric.ball_mem_nhds t₀ hδ] with z hz hzI θ hθ
        exact h6 θ ((convex_ball t₀ δ).ordConnected.out (Metric.mem_ball_self hδ) hz hθ)
          ⟨ht₀.1.trans hθ.1, hθ.2.trans hzI.2⟩
      filter_upwards [Eventually.prodMk_nhds h5 (eventually_nhdsWithin_iff.1 hP')] with
        q hq hqL hqI _ θ hθ
      exact h4 (hq.1 hqI θ hθ) (hq.2 hqL)
    · have h1 : ContinuousWithinAt (fun q : ℝ × X => n q.1 q.2 * e₁ q.2 - M₁ q.1) (Icc a b ×ˢ L)
          (t₀, y) := (hc₁ _ ⟨ht₀, hy⟩).sub
        ((hm₁ t₀ ht₀).comp continuousWithinAt_fst fun q hq => hq.1)
      filter_upwards [eventually_nhdsWithin_iff.1 (h1.eventually_ne (sub_ne_zero.2 hy₁))] with
        q hq hqL hqI h
      exact absurd (sub_eq_zero.2 h) (hq ⟨hqI, hqL⟩)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    ((hd t₀ ht₀ x₂ hx₂).log hp₂.ne').hasDerivWithinAt
  refine Eventually.frequently ?_
  filter_upwards [h2.eventually_const_lt (u := γ - (r - B) / 4) (by linarith), self_mem_nhdsWithin,
    nhdsWithin_le_nhds key, Ioo_mem_nhdsGT ht₀'.2,
    nhdsWithin_le_nhds ((hd t₀ ht₀ x₂ hx₂).continuousAt.eventually_const_lt hp₂)] with
    z hz₂ (hz : t₀ < z) hz₁ hzb hzp
  have hzI : z ∈ Icc a b := ⟨ht₀.1.trans hz.le, hzb.2.le⟩
  obtain ⟨x₁, hx₁, e₁z : n z x₁ * e₁ x₁ = M₁ z⟩ := (hM₁ z hzI).2.1
  have h3 := hz₁ x₁ hx₁ hx₁ hzI e₁z
  have hI : ∀ θ ∈ Icc t₀ z, HasDerivAt (fun t => Real.log (n t x₁)) (n' θ x₁ / n θ x₁) θ :=
    fun θ hθ => (hd θ ⟨ht₀.1.trans hθ.1, hθ.2.trans hzI.2⟩ x₁ hx₁).log (h3 θ hθ).1.ne'
  have h4 := (convex_Icc t₀ z).image_sub_le_mul_sub_of_deriv_le (f := fun t => Real.log (n t x₁))
    (C := c) (fun θ hθ => (hI θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => (hI θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
    (fun θ hθ => (hI θ (interior_subset hθ)).deriv ▸ (h3 θ (interior_subset hθ)).2.le)
    t₀ (left_mem_Icc.2 hz.le) z (right_mem_Icc.2 hz.le) hz.le
  have h5 : Real.log (M₁ z) - Real.log (M₁ t₀) ≤ Real.log (n z x₁) - Real.log (n t₀ x₁) := by
    have hp := (h3 t₀ (left_mem_Icc.2 hz.le)).1
    have h := Real.log_le_log (mul_pos hp (he₁0 x₁ hx₁)) ((hM₁ t₀ ht₀).2.2 ⟨x₁, hx₁, rfl⟩)
    rw [Real.log_mul hp.ne' (he₁0 x₁ hx₁).ne'] at h
    rw [← e₁z, Real.log_mul (h3 z (right_mem_Icc.2 hz.le)).1.ne' (he₁0 x₁ hx₁).ne']
    linarith
  have h6 : Real.log (n z x₂) - Real.log (n t₀ x₂) ≤ Real.log (M₂ z) - Real.log (M₂ t₀) := by
    have h := Real.log_le_log (mul_pos hzp (he₂0 x₂ hx₂)) ((hM₂ z hzI).2.2 ⟨x₂, hx₂, rfl⟩)
    rw [Real.log_mul hzp.ne' (he₂0 x₂ hx₂).ne'] at h
    rw [← e₂t, Real.log_mul hp₂.ne' (he₂0 x₂ hx₂).ne']
    linarith
  have hz0 : 0 < z - t₀ := sub_pos.2 hz
  rw [slope_def_field, lt_div_iff₀ hz0] at hz₂
  rw [slope_def_field, div_lt_iff₀ hz0]
  simp only [Pi.sub_apply]
  nlinarith

/-- **The quotient of the two largest values** of a moving function with two weights hardly moves,
if at the maxima for the two weights the function grows at almost the same rate. -/
theorem abs_log_sub_log_le_of_maxima (hL : IsCompact L) (hab : a ≤ b)
    (hn : ContinuousOn (uncurry n) (Icc a b ×ˢ L)) (hn' : ContinuousOn (uncurry n') (Icc a b ×ˢ L))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ L, HasDerivAt (fun t => n t x) (n' t x) t) {e₁ e₂ : X → ℝ}
    (he₁ : ContinuousOn e₁ L) (he₂ : ContinuousOn e₂ L) (he₁0 : ∀ x ∈ L, 0 < e₁ x)
    (he₂0 : ∀ x ∈ L, 0 < e₂ x) {M₁ M₂ : ℝ → ℝ}
    (hM₁ : ∀ t ∈ Icc a b, 0 < M₁ t ∧ IsGreatest ((fun x => n t x * e₁ x) '' L) (M₁ t))
    (hM₂ : ∀ t ∈ Icc a b, 0 < M₂ t ∧ IsGreatest ((fun x => n t x * e₂ x) '' L) (M₂ t)) {B : ℝ}
    (hB : ∀ t ∈ Icc a b, ∀ x₁ ∈ L, ∀ x₂ ∈ L, n t x₁ * e₁ x₁ = M₁ t → n t x₂ * e₂ x₂ = M₂ t →
      |n' t x₁ / n t x₁ - n' t x₂ / n t x₂| ≤ B) :
    |(Real.log (M₁ b) - Real.log (M₂ b)) - (Real.log (M₁ a) - Real.log (M₂ a))| ≤ B * (b - a) := by
  have h₁ := log_sub_log_le_of_maxima hL hab hn hn' hd he₁ he₂ he₁0 he₂0 hM₁ hM₂
    fun t ht x₁ hx₁ x₂ hx₂ e₁ e₂ => (abs_le.1 (hB t ht x₁ hx₁ x₂ hx₂ e₁ e₂)).2
  have h₂ := log_sub_log_le_of_maxima hL hab hn hn' hd he₂ he₁ he₂0 he₁0 hM₂ hM₁ (B := B)
    fun t ht x₂ hx₂ x₁ hx₁ e₂ e₁ => by linarith [(abs_le.1 (hB t ht x₁ hx₁ x₂ hx₂ e₁ e₂)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Maxima

section Peaks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {F w f : X → ℝ} {D κ : ℝ} {U : Set X}

/-- A function that is at a point of a set at least as large as outside has its largest value in the
set. -/
theorem exists_mem_isGreatest (hF : Continuous F) {x : X} (hx : x ∈ U) (h : ∀ y ∉ U, F y ≤ F x) :
    ∃ x ∈ U, IsGreatest (range F) (F x) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  by_cases hyU : y ∈ U
  · exact ⟨y, hyU, mem_range_self y, forall_mem_range.2 fun z => hy (mem_univ z)⟩
  · exact ⟨x, hx, mem_range_self x, forall_mem_range.2 fun z => (hy (mem_univ z)).trans (h y hyU)⟩

/-- A weight that is constant on the set where a function concentrates multiplies the largest value
of the function by a number. -/
theorem exists_isGreatest_mul_exp (hF : Continuous F) (hw : Continuous w) (hf : Continuous f)
    (hwD : ∀ x y, w y ≤ w x + D) (hfD : ∀ x y, f y + w y ≤ f x + w x + D)
    (hfU : ∀ x ∈ U, f x = κ) (hU : ∃ x ∈ U, 0 < F x ∧ ∀ y ∉ U, F y ≤ Real.exp (-D) * F x) :
    ∃ M > 0, IsGreatest (range fun x => F x * Real.exp (w x)) M ∧
      IsGreatest (range fun x => F x * Real.exp (f x + w x)) (Real.exp κ * M) := by
  obtain ⟨x, hx, hx0, hxU⟩ := hU
  have h0 : ∀ v : X → ℝ, (∀ x y, v y ≤ v x + D) → ∀ y ∉ U,
      F y * Real.exp (v y) ≤ F x * Real.exp (v x) := fun v hv y hy => by
    refine (mul_le_mul (hxU y hy) (Real.exp_le_exp.2 (hv x y)) (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    rw [Real.exp_add, Real.exp_neg]
    field_simp
  have hA : Continuous fun x => F x * Real.exp (w x) := hF.mul hw.rexp
  have hB : Continuous fun x => F x * Real.exp (f x + w x) := hF.mul (hf.add hw).rexp
  obtain ⟨y, hy, hyA⟩ := exists_mem_isGreatest hA hx (h0 w hwD)
  obtain ⟨z, hz, hzB⟩ := exists_mem_isGreatest hB hx (h0 (fun x => f x + w x) hfD)
  have e : ∀ x ∈ U, F x * Real.exp (f x + w x) = Real.exp κ * (F x * Real.exp (w x)) :=
    fun x hx => by rw [hfU x hx, Real.exp_add]; ring
  refine ⟨_, (mul_pos hx0 (Real.exp_pos (w x))).trans_le (hyA.2 (mem_range_self x)), hyA, ?_⟩
  rw [← e y hy]
  refine ⟨mem_range_self y, forall_mem_range.2 fun x => (hzB.2 (mem_range_self x)).trans ?_⟩
  rw [e y hy]
  simp only [e z hz]
  exact mul_le_mul_of_nonneg_left (hyA.2 (mem_range_self z)) (Real.exp_pos κ).le

/-- **Concentrated functions do not move**: let functions concentrate exponentially on a set where a
weight `f` is one, and let them move to their pullbacks along a homeomorphism, which concentrate
where the weight vanishes.  Then the largest values with the weight `ε f` and without it cannot stay
in almost the same proportion. -/
theorem false_of_peaks (Ψ : X ≃ₜ X) {l : X → ℝ} (hf : Continuous f) (hl : Continuous l)
    (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf1 : ∀ x ∈ U, f x = 1) (hfU : ∀ x, Ψ x ∈ U → f x = 0)
    {δ c : ℝ} (hδ : 0 < δ)
    (H : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ Ioo (0 : ℝ) 1, ∃ A : ℝ, ∃ᶠ k : ℕ in atTop,
      ∃ (n₀ n₁ : X → ℝ) (r : ℝ), Continuous n₀ ∧ Continuous n₁ ∧ (∀ x, 0 ≤ n₀ x) ∧
        (∃ x ∈ U, 0 < n₀ x ∧ ∀ y ∉ U, n₀ y ≤ Real.exp (-(k * δ)) * n₀ x) ∧ 0 < r ∧
        (∀ x, n₁ x = r * n₀ (Ψ x)) ∧ ∀ M₀ M₀' M₁ M₁',
          IsGreatest (range fun x => n₀ x * Real.exp (k * (ε * f x + ζ * l x))) M₀ →
          IsGreatest (range fun x => n₀ x * Real.exp (k * (ζ * l x))) M₀' →
          IsGreatest (range fun x => n₁ x * Real.exp (k * (ε * f x + ζ * l x))) M₁ →
          IsGreatest (range fun x => n₁ x * Real.exp (k * (ζ * l x))) M₁' →
          |(Real.log M₁ - Real.log M₁') - (Real.log M₀ - Real.log M₀')| ≤
            k * (c * (ε ^ 2 + ζ ^ 2)) + A) : False := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  set ε := min (1 / 2) (min (δ / (1 + 2 * |K|)) (1 / (4 * (|c| + 1)))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : ε * (1 + 2 * |K|) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hεc : ε * (4 * (|c| + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hlK : ∀ x y, l y ≤ l x + 2 * |K| := fun x y => by
    linarith [(abs_le.1 ((hK x trivial).trans (le_abs_self K))).1,
      (abs_le.1 ((hK y trivial).trans (le_abs_self K))).2]
  obtain ⟨A, hA⟩ := H ε ⟨hε0, hε1⟩ ε ⟨hε0, hε1⟩
  obtain ⟨k, ⟨n₀, n₁, r, hn₀, hn₁, -, ⟨x, hx, hx0, hxU⟩, hr, hΨ, hM⟩, hk⟩ :=
    (hA.and_eventually (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * A / ε))).exists
  have hw : Continuous fun x => (k : ℝ) * (ε * l x) := by fun_prop
  have hf' : Continuous fun x => (k : ℝ) * (ε * f x) := by fun_prop
  have hwD : ∀ x y, (k : ℝ) * (ε * l y) ≤ k * (ε * l x) + k * δ := fun x y => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    nlinarith [mul_le_mul_of_nonneg_left (hlK x y) hε0.le]
  have hfD : ∀ x y, (k : ℝ) * (ε * f y) + k * (ε * l y) ≤
      k * (ε * f x) + k * (ε * l x) + k * δ := fun x y => by
    have h : ε * f y + ε * l y ≤ ε * f x + ε * l x + δ := by
      nlinarith [mul_le_mul_of_nonneg_left (hlK x y) hε0.le,
        mul_le_mul_of_nonneg_left (hf0 y).2 hε0.le, mul_nonneg hε0.le (hf0 x).1]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨M, hM0, h₀', h₀⟩ := exists_isGreatest_mul_exp hn₀ hw hf' hwD hfD
    (U := U) (κ := k * ε) (fun x hx => by rw [hf1 x hx, mul_one]) ⟨x, hx, hx0, hxU⟩
  obtain ⟨M', -, h₁', h₁⟩ := exists_isGreatest_mul_exp hn₁ hw hf' hwD hfD (U := Ψ ⁻¹' U) (κ := 0)
    (fun x hx => by rw [hfU x hx, mul_zero, mul_zero]) ⟨Ψ.symm x, by simpa using hx,
      by simpa [hΨ] using mul_pos hr hx0, fun y hy => by
        rw [hΨ, hΨ, Ψ.apply_symm_apply, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hxU _ hy) hr.le⟩
  have key := hM _ _ _ _ (by simpa only [mul_add] using h₀) h₀' (by simpa only [mul_add] using h₁)
    h₁'
  rw [Real.log_mul (Real.exp_pos _).ne' hM0.ne', Real.log_exp, Real.exp_zero, one_mul] at key
  rw [div_lt_iff₀ hε0] at hk
  have h1 := (abs_le.1 key).1
  have h2 : c * (ε ^ 2 + ε ^ 2) ≤ ε / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hεc hε0.le, le_abs_self c, sq_nonneg ε,
      mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ε)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (k.cast_nonneg (α := ℝ))]

end Peaks

end FurtherTheory.Faithful

end
