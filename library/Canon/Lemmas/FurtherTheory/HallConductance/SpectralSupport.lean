/-
The spectral measures of a positive generator with a gap above zero.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.SpectralGap

/-!
# A gap above the kernel of a positive generator

Let the generator `A` of a unitary group be positive with `γ A ≤ A²`.  Its spectral measures live on
`0` and `[γ, ∞)`, so if the fixed vectors are the multiples of one vector, `A` is at least `γ` on
the vectors orthogonal to it.

* `UnitaryGroup.ae_eq_zero_or_le`: the support of the spectral measures.
* `UnitaryGroup.mul_norm_sq_le_of_fixed`: the gap on the orthogonal of the fixed vectors.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- Inner products of two real functions of the generator at one vector are spectral integrals. -/
theorem inner_calculus_ofReal (hU : UnitaryGroup U) (v : H) {k l : ℝ →ᵇ ℂ} {g m : ℝ → ℝ}
    (hk : ∀ x, k x = g x) (hl : ∀ x, l x = m x) :
    ⟪hU.calculus k v, hU.calculus l v⟫_ℂ =
      ((∫ x, g x * m x ∂hU.spectralMeasure v : ℝ) : ℂ) := by
  rw [hU.inner_calculus_calculus, hU.inner_calculus, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun x => by simp [hk, hl])

/-- Bounded continuous real functions whose product with the variable is bounded give vectors in the
domain of the generator. -/
theorem exists_calculus_hasDerivAt (hU : UnitaryGroup U) (v : H) {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (hxC : ∀ x, |x * g x| ≤ C) : ∃ k xk : ℝ →ᵇ ℂ,
      (∀ x, k x = g x) ∧ (∀ x, xk x = x * k x) ∧
      HasDerivAt (fun t => U t (hU.calculus k v)) (I • hU.calculus xk v) 0 ∧
      (⟪hU.calculus k v, hU.calculus xk v⟫_ℂ).re = ∫ x, x * g x ^ 2 ∂hU.spectralMeasure v ∧
      ‖hU.calculus k v‖ ^ 2 = ∫ x, g x ^ 2 ∂hU.spectralMeasure v ∧
      ‖hU.calculus xk v‖ ^ 2 = ∫ x, (x * g x) ^ 2 ∂hU.spectralMeasure v := by
  let k : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => (g x : ℂ)) (by fun_prop) C fun x => by
    rw [norm_real]; exact hC x
  let xk : ℝ →ᵇ ℂ :=
    .ofNormedAddCommGroup (fun x => ((x * g x : ℝ) : ℂ)) (by fun_prop) C fun x => by
      rw [norm_real]; exact hxC x
  have hk : ∀ x, k x = g x := fun x => rfl
  have hxk : ∀ x, xk x = ((x * g x : ℝ) : ℂ) := fun x => rfl
  refine ⟨k, xk, hk, fun x => by rw [hk, hxk, ofReal_mul],
    hU.hasDerivAt_apply_calculus (fun x => by rw [hk, hxk, ofReal_mul]) v, ?_, ?_, ?_⟩
  · rw [hU.inner_calculus_ofReal v hk hxk, ofReal_re]
    exact integral_congr_ae (.of_forall fun x => by ring)
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hU.inner_calculus_ofReal v hk hk]
    exact integral_congr_ae (.of_forall fun x => by ring)
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hU.inner_calculus_ofReal v hxk hxk]
    exact integral_congr_ae (.of_forall fun x => by ring)

/-- **The support of the spectral measures.** If the generator `A` is positive and `γ A ≤ A²`, its
spectral measures live on `0` and `[γ, ∞)`. -/
theorem ae_eq_zero_or_le (hU : UnitaryGroup U) {γ : ℝ} (hγ : 0 ≤ γ)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hgap : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2) (v : H) :
    ∀ᵐ x ∂hU.spectralMeasure v, x = 0 ∨ γ ≤ x := by
  have hint : ∀ {f : ℝ → ℝ} {C : ℝ}, Continuous f → (∀ x, |f x| ≤ C) →
      Integrable f (hU.spectralMeasure v) := fun hf hC =>
    .of_bound hf.aestronglyMeasurable _ (.of_forall hC)
  -- nothing below zero
  have hneg : ∀ᵐ x ∂hU.spectralMeasure v, 0 ≤ x := by
    set g : ℝ → ℝ := fun x => max (-x) 0 / (1 + x ^ 2) with hg
    have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
    have hgc : Continuous g :=
      (by fun_prop : Continuous fun x : ℝ => max (-x) 0).div (by fun_prop) fun x => (hpos x).ne'
    have hm : ∀ x : ℝ, max (-x) 0 ≤ |x| := fun x => max_le (neg_le_abs x) (abs_nonneg x)
    have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
      rw [hg, abs_of_nonneg (div_nonneg (le_max_right _ _) (hpos x).le), div_le_one (hpos x)]
      nlinarith [hm x, sq_abs x, sq_nonneg (|x| - 1)]
    have hxg : ∀ x, |x * g x| ≤ 1 := fun x => by
      rw [hg, abs_mul, abs_of_nonneg (div_nonneg (le_max_right _ _) (hpos x).le), ← mul_div_assoc,
        div_le_one (hpos x)]
      nlinarith [mul_le_mul_of_nonneg_left (hm x) (abs_nonneg x), sq_abs x]
    have hle : ∀ x, 0 ≤ -(x * g x ^ 2) := fun x => by
      rcases le_total x 0 with hx | hx
      · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _))
      · rw [hg]
        simp [max_eq_right (neg_nonpos.2 hx)]
    obtain ⟨k, xk, -, -, hd, hre, -, -⟩ := hU.exists_calculus_hasDerivAt v hgc hg1 hxg
    have h0 := hnn _ _ hd
    rw [hre] at h0
    filter_upwards [(integral_eq_zero_iff_of_nonneg hle (hint (by fun_prop) (C := 1 * 1) fun x => by
      rw [abs_neg, sq, ← mul_assoc, abs_mul]
      exact mul_le_mul (hxg x) (hg1 x) (abs_nonneg _) zero_le_one)).1 (le_antisymm
        (by rw [integral_neg]; linarith) (integral_nonneg hle))] with x hx
    by_contra! hx0
    refine (mul_pos (neg_pos.2 hx0) (pow_pos (div_pos ?_ (hpos x)) 2)).ne'
      ((neg_mul _ _).trans hx)
    exact lt_max_of_lt_left (neg_pos.2 hx0)
  -- nothing in the gap
  have hmid : ∀ᵐ x ∂hU.spectralMeasure v, x * (γ - x) ≤ 0 := by
    set g : ℝ → ℝ := fun x => max (x * (γ - x)) 0 with hg
    have hgc : Continuous g := by fun_prop
    have h0 : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
    have hcase : ∀ x, g x = 0 ∨ 0 ≤ x ∧ x ≤ γ ∧ g x = x * (γ - x) := fun x => by
      rcases le_total (x * (γ - x)) 0 with hx | hx
      · exact .inl (max_eq_right hx)
      · refine .inr ⟨?_, ?_, max_eq_left hx⟩ <;> nlinarith
    have hb : ∀ x, |g x| ≤ γ ^ 2 := fun x => by
      rw [abs_of_nonneg (h0 x)]
      rcases hcase x with hx | ⟨h1, h2, hx⟩
      · rw [hx]; positivity
      · rw [hx]; nlinarith
    have hxb : ∀ x, |x * g x| ≤ γ * γ ^ 2 := fun x => by
      rcases hcase x with hx | ⟨h1, h2, -⟩
      · rw [hx, mul_zero, abs_zero]; positivity
      · rw [abs_mul, abs_of_nonneg h1]
        exact mul_le_mul h2 (hb x) (abs_nonneg _) hγ
    obtain ⟨k, xk, -, -, hd, hre, -, hsq⟩ := hU.exists_calculus_hasDerivAt v hgc
      (C := γ ^ 2 + γ * γ ^ 2) (fun x => (hb x).trans (le_add_of_nonneg_right (by positivity)))
      fun x => (hxb x).trans (le_add_of_nonneg_left (by positivity))
    have hle := hgap _ _ hd
    rw [hre, hsq] at hle
    have h3 : ∀ x, g x ^ 3 = γ * (x * g x ^ 2) - (x * g x) ^ 2 := fun x => by
      rcases hcase x with hx | ⟨-, -, hx⟩
      · rw [hx]; ring
      · rw [hx]; ring
    have hi : ∫ x, g x ^ 3 ∂hU.spectralMeasure v ≤ 0 := by
      simp only [h3]
      rw [integral_sub, integral_const_mul]
      · linarith
      · refine (hint (C := γ * γ ^ 2 * γ ^ 2) (by fun_prop) fun x => ?_).const_mul γ
        rw [sq, ← mul_assoc, abs_mul]
        exact mul_le_mul (hxb x) (hb x) (abs_nonneg _) (by positivity)
      · refine hint (C := (γ * γ ^ 2) ^ 2) (by fun_prop) fun x => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hxb x) 2
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (h0 x) 3)
      (hint (C := (γ ^ 2) ^ 3) (by fun_prop) fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 3)).1 (le_antisymm hi
          (integral_nonneg fun x => pow_nonneg (h0 x) 3))] with x hx
    exact max_eq_right_iff.1 (pow_eq_zero_iff three_ne_zero |>.1 hx)
  filter_upwards [hneg, hmid] with x h1 h2
  by_contra! h
  have := mul_pos (h1.lt_of_ne' h.1) (sub_pos.2 h.2)
  linarith

/-- Functions that agree at almost every point of the spectral measure of a vector agree on it. -/
theorem calculus_apply_congr (hU : UnitaryGroup U) {v : H} {f g : ℝ →ᵇ ℂ}
    (h : ∀ᵐ x ∂hU.spectralMeasure v, f x = g x) : hU.calculus f v = hU.calculus g v := by
  rw [← sub_eq_zero, ← sub_apply, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ),
    hU.inner_calculus_calculus, hU.inner_calculus]
  refine integral_eq_zero_of_ae (h.mono fun x hx => ?_)
  simp [hx]

/-- **The gap above a simple kernel.** If the generator `A` is positive with `γ A ≤ A²` and the
fixed vectors are the multiples of `Ω`, then `A` is at least `γ` on the orthogonal of `Ω`. -/
theorem mul_norm_sq_le_of_fixed (hU : UnitaryGroup U) {γ : ℝ} (hγ : 0 < γ) {Ω : H}
    (hΩ : ∀ t, U t Ω = Ω) (hfix : ∀ x, (∀ t, U t x = x) → ∃ c : ℂ, x = c • Ω)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hgap : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2)
    {v w : H} (hv : ⟪Ω, v⟫_ℂ = 0) (hw : HasDerivAt (fun t => U t v) (I • w) 0) :
    γ * ‖v‖ ^ 2 ≤ (⟪v, w⟫_ℂ).re := by
  have hsupp := hU.ae_eq_zero_or_le hγ.le hnn hgap v
  have hint : ∀ {f : ℝ → ℝ} {C : ℝ}, Continuous f → (∀ x, |f x| ≤ C) →
      Integrable f (hU.spectralMeasure v) := fun hf hC =>
    .of_bound hf.aestronglyMeasurable _ (.of_forall hC)
  -- the part at zero is fixed, hence absent
  have hle : ∀ᵐ x ∂hU.spectralMeasure v, γ ≤ x := by
    set p : ℝ → ℝ := fun x => max (1 - x / γ) 0 ⊓ 1 with hp
    have hpc : Continuous p := by fun_prop
    have hp0 : ∀ x, 0 ≤ p x := fun x => le_min (le_max_right _ _) zero_le_one
    have hp1 : ∀ x, |p x| ≤ 1 := fun x => by rw [abs_of_nonneg (hp0 x)]; exact min_le_right _ _
    let k : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x : ℝ => (p x : ℂ)) (by fun_prop) 1 fun x => by
      rw [norm_real]; exact hp1 x
    have hk : ∀ x, k x = p x := fun x => rfl
    obtain ⟨c, hc⟩ := hfix (hU.calculus k v) fun t => by
      rw [← hU.calculus_char t]
      refine Eq.trans (DFunLike.congr_fun (map_mul hU.calculus (TrigPoly.char t) k).symm v) ?_
      refine hU.calculus_apply_congr (hsupp.mono fun x hx => ?_)
      rcases hx with rfl | hx
      · simp [TrigPoly.char_apply]
      · simp [hk, hp, sub_nonpos.2 ((one_le_div hγ).2 hx)]
    have h0 : ⟪hU.calculus k v, hU.calculus k v⟫_ℂ = 0 := by
      nth_rewrite 1 [hc]
      rw [inner_smul_left, hU.inner_calculus_eq_zero hΩ hv, mul_zero]
    rw [hU.inner_calculus_ofReal v hk hk, ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hp0 x) (hp0 x)) (hint (C := 1 * 1) (hpc.mul hpc) fun x => by
        rw [abs_mul]; exact mul_le_mul (hp1 x) (hp1 x) (abs_nonneg _) zero_le_one)] at h0
    filter_upwards [hsupp, h0] with x h1 h2
    refine h1.resolve_left ?_
    rintro rfl
    simp [hp] at h2
  -- cut-offs
  choose g _ xg hg1 _ hg _ hxg using exists_cutoff
  have hg0 : ∀ n x, g n x = ((Real.exp (-x ^ 2 / (n + 1)) : ℝ) : ℂ) := hg
  have hlim : ∀ u, Tendsto (fun n => hU.calculus (g n) u) atTop (𝓝 u) := fun u => by
    have h := hU.tendsto_calculus (f := 1) hg1 (fun x => ?_) u
    · rwa [map_one, one_apply_eq_self] at h
    · simp only [hg0, BoundedContinuousFunction.coe_one, Pi.one_apply]
      have h : Tendsto (fun n : ℕ => -x ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h2 := (continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h)
      rwa [Real.exp_zero, ofReal_one] at h2
  have hn : ∀ n, γ * ‖hU.calculus (g n) v‖ ^ 2 ≤
      (⟪hU.calculus (g n) v, hU.calculus (g n) w⟫_ℂ).re := fun n => by
    set e : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / (n + 1))
    have hxe : ∀ x, xg n x = ((x * e x : ℝ) : ℂ) := fun x => by rw [hxg, hg0, ofReal_mul]
    have he : ∀ x, |e x| ≤ 1 := fun x => by
      rw [← Real.norm_eq_abs, ← norm_real, ← hg0]
      exact ((g n).norm_coe_le_norm x).trans (hg1 n)
    have hxb : ∀ x, |x * e x| ≤ ‖xg n‖ := fun x => by
      rw [← Real.norm_eq_abs, ← norm_real, ← hxe]
      exact (xg n).norm_coe_le_norm x
    rw [hU.calculus_apply_generator (hxg n) hw, hU.inner_calculus_ofReal v (hg0 n) hxe, ofReal_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), hU.inner_calculus_ofReal v (hg0 n) (hg0 n),
      RCLike.re_to_complex, ofReal_re, ← integral_const_mul]
    refine integral_mono_ae ((hint (C := 1 * 1) (by fun_prop) fun x => ?_).const_mul γ)
      (hint (C := 1 * ‖xg n‖) (by fun_prop) fun x => ?_) (hle.mono fun x hx => ?_)
    · rw [abs_mul]
      exact mul_le_mul (he x) (he x) (abs_nonneg _) zero_le_one
    · rw [abs_mul]
      exact mul_le_mul (he x) (hxb x) (abs_nonneg _) zero_le_one
    · show γ * (e x * e x) ≤ e x * (x * e x)
      nlinarith [mul_le_mul_of_nonneg_right hx (mul_self_nonneg (e x))]
  refine le_of_tendsto_of_tendsto' (((hlim v).norm.pow 2).const_mul γ)
    ((continuous_re.tendsto _).comp ((hlim v).inner (hlim w))) hn

end UnitaryGroup
