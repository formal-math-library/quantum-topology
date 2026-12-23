/-
Holomorphic sections with peaks.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFamily

/-!
# Holomorphic sections with peaks

In homogeneous coordinates `Z` that separate the points of the moduli space let a polynomial `R`
vanish over the reducible points.  Where `|R(Z)| |Z|` is largest the product of `R` and of a linear
form has a peak, which is strict to second order, so the points nearby are peaks of such products
too.

## Main results

* `FurtherTheory.Faithful.eventually_exists_peak`: peaks of products of a function and of a linear
  form on a compact space.
* `FurtherTheory.Faithful.ProjectiveFrame.exists_peaks`: every open set that meets a certain open
  set of irreducible points contains a point at which a holomorphic section is larger than anywhere
  outside the set.
-/

open FlatConnection QuantumRep.SUn Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- Near a maximum that is strict to second order a function lies under its tangents. -/
theorem eventually_sub_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {c : ℝ} (hf : ContDiffAt ℝ 2 f 0) (hc : 0 < c)
    (hmax : ∀ᶠ v in 𝓝 0, f v ≤ f 0 - c * ‖v‖ ^ 2) :
    ∀ᶠ q in 𝓝 ((0, 0) : E × E),
      f q.2 - f q.1 - fderiv ℝ f q.1 (q.2 - q.1) ≤ -(c / 2) * ‖q.2 - q.1‖ ^ 2 := by
  have h0 : fderiv ℝ f 0 = 0 := IsLocalMax.fderiv_eq_zero <| hmax.mono fun v hv =>
    hv.trans (sub_le_self _ (by positivity))
  have hs := ((hf.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt one_ne_zero).isLittleO.def
    (c := c / 4) (by positivity)
  have hd : ∀ᶠ v in 𝓝 (0 : E), DifferentiableAt ℝ f v :=
    (hf.eventually (by simp)).mono fun v hv => hv.differentiableAt (by norm_num)
  rw [nhds_prod_eq] at hs
  obtain ⟨δ, hδ, h⟩ := nhds_basis_ball.prod_self.eventually_iff.1 hs
  obtain ⟨δ', hδ', h'⟩ := nhds_basis_ball.eventually_iff.1 (hd.and hmax)
  set r := min δ δ' / 3 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 3 * r ≤ δ := by rw [hr]; linarith [min_le_left δ δ']
  have hr2 : 3 * r ≤ δ' := by rw [hr]; linarith [min_le_right δ δ']
  rw [nhds_prod_eq]
  refine nhds_basis_ball.prod_self.eventually_iff.2 ⟨r, hr0, ?_⟩
  rintro ⟨y, x⟩ ⟨hy, hx⟩
  simp only [mem_ball, dist_zero_right] at hy hx h h'
  obtain ⟨v, rfl⟩ : ∃ v, x = y + v := ⟨x - y, by simp⟩
  simp only [add_sub_cancel_left]
  have hv : ‖v‖ < 2 * r := by
    have := norm_sub_le (y + v) y
    rw [add_sub_cancel_left] at this
    linarith
  have ht : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • v‖ ≤ ‖v‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => f (y + t • v) - f (t • v) - t * fderiv ℝ f y v)
    (f' := fun t => fderiv ℝ f (y + t • v) v - fderiv ℝ f (t • v) v - fderiv ℝ f y v)
    (C := c / 2 * ‖v‖ ^ 2) (fun t ht' => ?_) fun t ht' => ?_
  · simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at h1
    have h2 := (h' (hv.trans_le (by linarith))).2
    have h3 := (abs_le.1 h1).2
    linarith
  · have h2 : ∀ w : E, HasDerivAt (fun t : ℝ => w + t • v) v t := fun w => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add w
    have h3 := (h' ((norm_add_le _ _).trans_lt (by linarith [ht t ht']))).1.hasFDerivAt
      (x := y + t • v) |>.comp_hasDerivAt t (h2 y)
    have h4 := (h' ((ht t ht').trans_lt (by linarith))).1.hasFDerivAt (x := t • v)
      |>.comp_hasDerivAt t (by simpa using h2 0)
    exact ((h3.sub h4).sub (by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ f y v))).hasDerivWithinAt
  · have ht := ht t (Set.Ico_subset_Icc_self ht')
    have h2 := h (x := (y + t • v, y)) ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt
      (by linarith)), mem_ball_zero_iff.2 (by linarith)⟩
    have h3 := h (x := (t • v, 0)) ⟨mem_ball_zero_iff.2 (ht.trans_lt (by linarith)),
      mem_ball_self hδ⟩
    simp only [add_sub_cancel_left, h0, sub_zero] at h2 h3
    have h4 : fderiv ℝ f (y + t • v) v - fderiv ℝ f (t • v) v - fderiv ℝ f y v =
        (fderiv ℝ f (y + t • v) - fderiv ℝ f y - fderiv ℝ (fderiv ℝ f) 0 (t • v)) v -
          (fderiv ℝ f (t • v) - fderiv ℝ (fderiv ℝ f) 0 (t • v)) v := by
      simp only [sub_apply]
      ring
    have h5 : c / 4 * ‖t • v‖ * ‖v‖ ≤ c / 4 * ‖v‖ ^ 2 := by
      rw [mul_assoc, sq]
      gcongr
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    linarith [ContinuousLinearMap.le_of_opNorm_le _ h2 v,
      ContinuousLinearMap.le_of_opNorm_le _ h3 v]

/-- Near a maximum that is strict to second order a function on a complex space has, up to the
logarithm of the norm of an affine function, a strict maximum at every point. -/
theorem eventually_norm_sq_mul_exp_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : W → ℝ} {c : ℝ} (hf : ContDiffAt ℝ 2 f 0) (hc : 0 < c)
    (hmax : ∀ᶠ v in 𝓝 0, f v ≤ f 0 - c * ‖v‖ ^ 2) :
    ∀ᶠ q in 𝓝 ((0, 0) : W × W), q.2 ≠ q.1 →
      ‖1 - StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f q.1) (q.2 - q.1) / 2‖ ^ 2 *
        Real.exp (f q.2) < Real.exp (f q.1) := by
  have h0 : fderiv ℝ f 0 = 0 := IsLocalMax.fderiv_eq_zero <| hmax.mono fun v hv =>
    hv.trans (sub_le_self _ (by positivity))
  have h1 : Tendsto (fun q : W × W => ‖fderiv ℝ f q.1‖ ^ 2) (𝓝 (0, 0)) (𝓝 0) := by
    have h2 : ContinuousAt (fderiv ℝ f) ((0, 0) : W × W).1 :=
      (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    simpa [h0] using (h2.comp continuousAt_fst).norm.tendsto.pow 2
  filter_upwards [eventually_sub_fderiv_le hf hc hmax, h1.eventually_lt_const (half_pos hc)] with
    ⟨y, x⟩ h2 h3 hxy
  set ζ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f y) (x - y) with hζ
  have h4 : ‖ζ‖ ≤ ‖fderiv ℝ f y‖ * ‖x - y‖ := StrongDual.norm_extendRCLike_bound _ _
  have h5 : ζ.re = fderiv ℝ f y (x - y) :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) (fderiv ℝ f y) (x - y)
  have h6 : ‖1 - ζ / 2‖ ^ 2 = 1 + (-fderiv ℝ f y (x - y) + ‖ζ‖ ^ 2 / 4) := by
    rw [← h5, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h7 : 0 < ‖x - y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    positivity
  have h8 : ‖ζ‖ ^ 2 ≤ ‖fderiv ℝ f y‖ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
  refine (mul_le_mul_of_nonneg_right ((h6.trans_le (add_comm _ _).le).trans (Real.add_one_le_exp _))
    (Real.exp_nonneg _)).trans_lt ?_
  rw [← Real.exp_add]
  refine Real.exp_lt_exp.2 ?_
  simp only at h2 h3
  nlinarith

section Peaks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ} {x₀ : E}
  {L : E →L[ℂ] ℂ} (h0 : x₀ ≠ 0) (hL : ∀ v, L v * (‖x₀‖ : ℂ) ^ 2 = inner ℂ x₀ v)

include hL

include h0 in
/-- The coordinate along a vector is one at this vector. -/
theorem apply_self_of_inner : L x₀ = 1 := by
  have h1 := hL x₀
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : (‖x₀‖ : ℂ) ^ 2 ≠ 0 := by simpa using h0
  exact mul_right_cancel₀ h2 (h1.trans (one_mul _).symm)

/-- The norm in terms of the coordinate along a vector and of the component orthogonal to it. -/
theorem norm_sq_add_of_inner {v : E} (hv : L v = 0) (a : ℂ) :
    ‖a • x₀ + v‖ ^ 2 = ‖a‖ ^ 2 * ‖x₀‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 : inner ℂ (a • x₀) v = 0 := by
    rw [inner_smul_left, ← hL, hv, zero_mul, mul_zero]
  rw [← mul_pow, ← norm_smul]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1

include h0 in
/-- If `exp f` times the square of the norm is largest at a vector, then `f`, as a function on the
vectors orthogonal to it, has a maximum there that is strict to second order. -/
theorem eventually_le_sub_norm_sq
    (hle : ∀ᶠ x in 𝓝 x₀, Real.exp (f x) * ‖x‖ ^ 2 ≤ Real.exp (f x₀) * ‖x₀‖ ^ 2) :
    ∀ᶠ v in 𝓝 0, f (x₀ + (v - L v • x₀)) - ‖L v‖ ^ 2 / 2 ≤
      f x₀ - 1 / (2 * ‖x₀‖ ^ 2) * ‖v‖ ^ 2 := by
  have hN : 0 < ‖x₀‖ := norm_pos_iff.2 h0
  have h1 : Tendsto (fun v => x₀ + (v - L v • x₀)) (𝓝 0) (𝓝 x₀) := by
    have : Continuous fun v => x₀ + (v - L v • x₀) := by fun_prop
    simpa using this.tendsto 0
  have h2 : ∀ᶠ v : E in 𝓝 0, ‖v - L v • x₀‖ < ‖x₀‖ := by
    have : Continuous fun v => ‖v - L v • x₀‖ := by fun_prop
    exact (this.tendsto 0).eventually_lt_const (by simpa using hN)
  filter_upwards [h1.eventually hle, h2] with v h3 h4
  set w := v - L v • x₀ with hw
  have hLw : L w = 0 := by
    rw [hw, map_sub, map_smul, apply_self_of_inner h0 hL, smul_eq_mul, mul_one, sub_self]
  have h5 : ‖v‖ ^ 2 = ‖L v‖ ^ 2 * ‖x₀‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← norm_sq_add_of_inner hL hLw, hw, add_sub_cancel]
  have h6 : ‖x₀ + w‖ ^ 2 = ‖x₀‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa using norm_sq_add_of_inner hL hLw 1
  set t := ‖w‖ ^ 2 / ‖x₀‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg w) h4.le 2)
  have h7 : ‖w‖ ^ 2 = t * ‖x₀‖ ^ 2 := by rw [ht]; field_simp
  have h8 : f (x₀ + w) + Real.log (1 + t) ≤ f x₀ := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by positivity)]
    rw [h6, h7] at h3
    refine le_of_mul_le_mul_right (a := ‖x₀‖ ^ 2) ?_ (by positivity)
    linarith
  have h9 : t / 2 ≤ 2 * t / (t + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h10 : 1 / (2 * ‖x₀‖ ^ 2) * ‖v‖ ^ 2 = ‖L v‖ ^ 2 / 2 + t / 2 := by
    rw [h5, h7]
    field_simp
  linarith [Real.le_log_one_add_of_nonneg ht0]

omit hL in
/-- **Peaks on a compact space**: if the product of the norms of a function `r` and of a vector
valued function `z` is largest at a point, then every point near it is a peak of the product of `r`
and of a linear form in `z`. -/
theorem eventually_exists_peak {X : Type*} [TopologicalSpace X] [CompactSpace X] {z : X → E}
    {r : X → ℂ} {p₀ : X} (hz : Continuous z) (hr : Continuous r) (hz0 : ∀ p, z p ≠ 0)
    (hp₀ : ∀ p, ‖r p‖ * ‖z p‖ ≤ ‖r p₀‖ * ‖z p₀‖) (hf : ContDiffAt ℝ 2 f (z p₀))
    (hfr : ∀ (a : ℂ) x q, z q = a • x → r q ≠ 0 → Real.exp (f x) = (‖a‖ * ‖r q‖) ^ 2)
    (hsurj : ∀ᶠ x in 𝓝 (z p₀), ∃ (a : ℂ) (q : X), z q = a • x ∧ r q ≠ 0)
    (hr0 : ∀ (a : ℂ) q, z q = a • z p₀ → r q ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ β : E →L[ℂ] ℂ, r p * β (z p) ≠ 0 ∧
      ∀ q, (∀ a : ℂ, z q ≠ a • z p) → ‖r q * β (z q)‖ < ‖r p * β (z p)‖ := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℂ] ℂ, ∀ v, L v * (‖z p₀‖ : ℂ) ^ 2 = inner ℂ (z p₀) v :=
    ⟨((‖z p₀‖ : ℂ) ^ 2)⁻¹ • innerSL ℂ (z p₀), fun v => by
      have : (‖z p₀‖ : ℂ) ≠ 0 := by simpa using hz0 p₀
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp⟩
  have h0 := hz0 p₀
  have hL1 := apply_self_of_inner h0 hL
  have hr₀ : r p₀ ≠ 0 := hr0 1 p₀ (one_smul _ _).symm
  have hf0 : Real.exp (f (z p₀)) = ‖r p₀‖ ^ 2 := by
    rw [hfr 1 _ p₀ (one_smul _ _).symm hr₀, norm_one, one_mul]
  set g : E → ℝ := fun v => f (z p₀ + (v - L v • z p₀)) - ‖L v‖ ^ 2 / 2 with hg
  have hg0 : g 0 = f (z p₀) := by simp [hg]
  have hgL : ∀ v, L v = 0 → g v = f (z p₀ + v) := fun v hv => by simp [hg, hv]
  have hgd : ContDiffAt ℝ 2 g 0 := by
    have h1 : ContDiff ℝ 2 L := (L.restrictScalars ℝ).contDiff
    have h2 : ContDiffAt ℝ 2 (fun v => z p₀ + (v - L v • z p₀)) 0 := by fun_prop
    refine ContDiffAt.sub (ContDiffAt.comp (g := f) 0 (by simpa using hf) h2) ?_
    exact ((h1.norm_sq ℝ).contDiffAt).div_const 2
  have hmax := eventually_le_sub_norm_sq (f := f) h0 hL (hsurj.mono fun x ⟨a, q, hq, hrq⟩ => by
    rw [hfr a x q hq hrq, hf0, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((le_of_eq ?_).trans (hp₀ q)) 2
    rw [hq, norm_smul]
    ring)
  rw [← hg0] at hmax
  have hloc := eventually_norm_sq_mul_exp_lt hgd (by positivity) hmax
  let γ : E → StrongDual ℂ E := fun y => StrongDual.extendRCLike (fderiv ℝ g y)
  have hγ : ContinuousAt γ 0 :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := E)).continuous.continuousAt.comp
      (hgd.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hγ0 : γ 0 = 0 := by
    have h1 : fderiv ℝ g 0 = 0 := IsLocalMax.fderiv_eq_zero <| hmax.mono fun v hv =>
      hv.trans (sub_le_self _ (by positivity))
    simp only [γ, h1]
    exact map_zero (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := E))
  let β : E → E →L[ℂ] ℂ := fun y => L - (2 : ℂ)⁻¹ • ((γ y).comp
    (ContinuousLinearMap.id ℂ E - L.smulRight (z p₀ + y)))
  have hβ : ∀ y x, β y x = L x - γ y (x - L x • (z p₀ + y)) / 2 := fun y x => by
    simp [β, div_eq_inv_mul]
  have hsq : ∀ (y w : E) (a : ℂ) q, L w = 0 → z q = a • (z p₀ + w) → r q ≠ 0 →
      ‖r q * β y (z q)‖ ^ 2 = ‖1 - γ y (w - y) / 2‖ ^ 2 * Real.exp (g w) :=
    fun y w a q hw hq hrq => by
    have h1 : L (z q) = a := by rw [hq, map_smul, map_add, hL1, hw, add_zero, smul_eq_mul, mul_one]
    have h2 : z q - a • (z p₀ + y) = a • (w - y) := by rw [hq, ← smul_sub, add_sub_add_left_eq_sub]
    rw [hgL w hw, hfr a _ q hq hrq, hβ, h1, h2, map_smul, smul_eq_mul,
      show a - a * γ y (w - y) / 2 = a * (1 - γ y (w - y) / 2) by ring, norm_mul, norm_mul]
    ring
  have key : ∀ᶠ y in 𝓝 (0 : E), ∀ q ∈ Set.univ, L y = 0 → ‖r q * β y (z q)‖ ^ 2 < Real.exp (g y) ∨
      ∃ a : ℂ, z q = a • (z p₀ + y) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases h1 : L (z p) ≠ 0 ∧ z p = L (z p) • z p₀
    · have h2 : ContinuousAt (fun q => (L (z q))⁻¹ • z q - z p₀) p :=
        (((L.continuous.comp hz).continuousAt.inv₀ h1.1).smul hz.continuousAt).sub
          continuousAt_const
      have h3 : (L (z p))⁻¹ • z p - z p₀ = 0 := by
        nth_rw 2 [h1.2]
        rw [smul_smul, inv_mul_cancel₀ h1.1, one_smul, sub_self]
      have h4 : Tendsto (fun q : E × X => (q.1, (L (z q.2))⁻¹ • z q.2 - z p₀)) (𝓝 (0, p))
          (𝓝 (0, 0)) := by
        have := (continuousAt_fst (p := ((0 : E), p))).prodMk (h2.comp continuousAt_snd)
        simpa [h3] using this.tendsto
      filter_upwards [h4.eventually hloc,
        continuousAt_snd.eventually ((L.continuous.comp hz).continuousAt.eventually_ne h1.1),
        continuousAt_snd.eventually (hr.continuousAt.eventually_ne (hr0 _ _ h1.2))] with
        ⟨y, q⟩ h5 h6 h7 _
      have h6 : L (z q) ≠ 0 := h6
      have h8 : z q = L (z q) • (z p₀ + ((L (z q))⁻¹ • z q - z p₀)) := by
        rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ h6, one_smul]
      by_cases h9 : (L (z q))⁻¹ • z q - z p₀ = y
      · exact Or.inr ⟨_, h9 ▸ h8⟩
      · refine Or.inl ((hsq y _ _ q ?_ h8 h7).trans_lt (h5 h9))
        rw [map_sub, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ h6, sub_self]
    · have h2 : ‖r p * β 0 (z p)‖ ^ 2 < Real.exp (g 0) := by
        rw [hβ, hγ0, zero_apply, zero_div, sub_zero, hg0, hf0, norm_mul]
        refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
        by_cases h2 : r p = 0 ∨ L (z p) = 0
        · rcases h2 with h2 | h2 <;> simpa [h2] using hr₀
        rw [not_or] at h2
        have h3 : L (z p - L (z p) • z p₀) = 0 := by
          rw [map_sub, map_smul, hL1, smul_eq_mul, mul_one, sub_self]
        have h4 := norm_sq_add_of_inner hL h3 (L (z p))
        have h5 := norm_pos_iff.2 (sub_ne_zero.2 fun h5 => h1 ⟨h2.2, h5⟩)
        rw [add_sub_cancel, ← mul_pow] at h4
        have h6 : ‖L (z p)‖ * ‖z p₀‖ < ‖z p‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
          rw [h4]
          exact lt_add_of_pos_right _ (by positivity))
        refine lt_of_mul_lt_mul_right (a := ‖z p₀‖) ?_ (norm_nonneg _)
        rw [mul_assoc]
        exact (mul_lt_mul_of_pos_left h6 (norm_pos_iff.2 h2.1)).trans_le (hp₀ p)
      have h3 : ContinuousAt (fun q : E × X => ‖r q.2 * β q.1 (z q.2)‖ ^ 2) (0, p) := by
        simp only [hβ]
        have h3 : ContinuousAt (fun q : E × X => γ q.1) (0, p) :=
          ContinuousAt.comp (g := γ) (x := ((0 : E), p)) hγ continuousAt_fst
        have h4 : Continuous fun q : E × X => z q.2 - L (z q.2) • (z p₀ + q.1) := by fun_prop
        have h5 : Continuous fun q : E × X => L (z q.2) := by fun_prop
        exact ((hr.comp continuous_snd).continuousAt.mul (h5.continuousAt.sub
          ((h3.clm_apply h4.continuousAt).div_const 2))).norm.pow 2
      have h4 : ContinuousAt (fun q : E × X => Real.exp (g q.1)) (0, p) :=
        (ContinuousAt.comp (g := g) (x := ((0 : E), p)) hgd.continuousAt continuousAt_fst).rexp
      filter_upwards [h3.eventually_lt h4 h2] with q hq _ using Or.inl hq
  have hLz : Continuous fun p => L (z p) := by fun_prop
  have h1 : L (z p₀) ≠ 0 := by rw [hL1]; exact one_ne_zero
  have h2 : Tendsto (fun q => (L (z q))⁻¹ • z q - z p₀) (𝓝 p₀) (𝓝 0) := by
    have h3 : ContinuousAt (fun q => (L (z q))⁻¹ • z q - z p₀) p₀ :=
      ((hLz.continuousAt.inv₀ h1).smul hz.continuousAt).sub continuousAt_const
    simpa [hL1] using h3.tendsto
  filter_upwards [h2.eventually key, hLz.continuousAt.eventually_ne h1,
    hr.continuousAt.eventually_ne hr₀] with p h3 h4 h5
  have h6 : L ((L (z p))⁻¹ • z p - z p₀) = 0 := by
    rw [map_sub, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ h4, sub_self]
  have h7 : ‖r p * β ((L (z p))⁻¹ • z p - z p₀) (z p)‖ ^ 2 =
      Real.exp (g ((L (z p))⁻¹ • z p - z p₀)) := by
    rw [hsq _ _ _ p h6 (by rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ h4, one_smul]) h5,
      sub_self, map_zero, zero_div, sub_zero, norm_one, one_pow, one_mul]
  refine ⟨β ((L (z p))⁻¹ • z p - z p₀), fun h8 => ?_,
    fun q hq => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
  · rw [h8, norm_zero, zero_pow two_ne_zero] at h7
    exact (Real.exp_pos _).ne h7
  rw [h7]
  refine (h3 q trivial h6).resolve_right fun ⟨a, ha⟩ => hq (a * (L (z p))⁻¹) ?_
  rw [ha, add_sub_cancel, smul_smul]

end Peaks

/-- The projection of the circle bundle is open. -/
theorem isOpenMap_proj {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) : IsOpenMap Q.proj :=
    fun U hU => by
  have h1 : Q.proj ⁻¹' (Q.proj '' U) = ⋃ c : Circle, (fun p : Q.Total => c • p) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨c, rfl⟩ := (Q.proj_eq_iff p q).1 hqp.symm
      exact ⟨c, hq⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, hc, ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm⟩
  rw [← Q.isQuotientMap_proj.isOpen_preimage, h1]
  exact isOpen_iUnion fun c => hU.preimage (continuous_const_smul c)

namespace ProjectiveFrame

variable {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  (F : ProjectiveFrame Q h hh m) (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]
  (hF : ∀ p q (a : ℂ), F.toFun q = a • F.toFun p → Q.proj q = Q.proj p)

include hm hF

/-- There is an open set of irreducible points at each of which some holomorphic section is larger
than anywhere else. -/
theorem exists_isOpen_forall_norm_lt : ∃ V : Set (SpecialUnitaryModuli g n d), IsOpen V ∧
    V.Nonempty ∧ V ⊆ irreducibleModuli g n d ∧ ∀ x ∈ V,
      ∃ k, ∃ s ∈ Q.globalSections k h hh, ∃ p, Q.proj p = x ∧ s p ≠ 0 ∧
        ∀ q, Q.proj q ≠ x → ‖s q‖ < ‖s p‖ := by
  obtain ⟨u, -, hu⟩ := F.exists_potential hm hF
  obtain ⟨l, R, hR, hRl, hR0⟩ := F.exists_equation
  let z : Q.Total → EuclideanSpace ℂ (Fin m) := fun p => WithLp.toLp 2 (F.toFun p)
  let r : Q.Total → ℂ := fun p => MvPolynomial.eval (F.toFun p) R
  have hz : Continuous z := (PiLp.continuous_toLp 2 _).comp F.continuous_toFun
  have hz0 : ∀ p, z p ≠ 0 := fun p hp => F.ne_zero p (congrArg WithLp.ofLp hp)
  have hr : Continuous r := (MvPolynomial.continuous_eval R).comp F.continuous_toFun
  have hrz : ∀ (a : ℂ) p q, z q = a • z p → r q = a ^ l * r p := fun a p q hq => by
    rw [← eval_smul_of_isHomogeneous hRl, ← show F.toFun q = a • F.toFun p from
      congrArg WithLp.ofLp hq]
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn
    ⟨(Classical.arbitrary (IrrTotal Q)).1, Set.mem_univ _⟩ (hr.norm.mul hz.norm).continuousOn
  have hr₀ : r p₀ ≠ 0 := fun h0 => by
    refine hR (MvPolynomial.funext fun x => ?_)
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm x
    have h1 : ‖r p‖ * ‖z p‖ ≤ 0 := (hp₀ (Set.mem_univ p)).trans (by simp [h0])
    have h3 : ‖r p‖ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_left h1 (norm_pos_iff.2 (hz0 p))) (norm_nonneg _)
    rw [eval_smul_of_isHomogeneous hRl, show MvPolynomial.eval (F.toFun p) R = 0 from
      norm_eq_zero.1 h3, mul_zero, map_zero]
  obtain ⟨-, hirr₀, hbase₀⟩ := hR0 1 p₀ (by rwa [one_smul])
  let f : EuclideanSpace ℂ (Fin m) → ℝ := fun x =>
    2 * Real.log ‖MvPolynomial.eval x.ofLp R‖ - (l + 1) * u x.ofLp
  have hx : ∀ (x : EuclideanSpace ℂ (Fin m)) (a : ℂ) q, z q = a • x → a ≠ 0 ∧
      x.ofLp = a⁻¹ • F.toFun q := fun x a q hq => by
    have ha : a ≠ 0 := fun h0 => hz0 q (by rw [hq, h0, zero_smul])
    exact ⟨ha, by rw [show F.toFun q = a • x.ofLp from congrArg WithLp.ofLp hq, smul_smul,
      inv_mul_cancel₀ ha, one_smul]⟩
  have hc : Continuous fun x : EuclideanSpace ℂ (Fin m) => MvPolynomial.eval x.ofLp R :=
    (MvPolynomial.continuous_eval R).comp (PiLp.continuous_ofLp 2 _)
  have hf : ContDiffAt ℝ 2 f (z p₀) := by
    have h1 : ContDiff ℝ 2 fun x : EuclideanSpace ℂ (Fin m) => x.ofLp :=
      ((EuclideanSpace.equiv (Fin m) ℂ).toContinuousLinearMap.restrictScalars ℝ).contDiff
    have h2 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℂ (Fin m) => MvPolynomial.eval x.ofLp R)
      (z p₀) := (((contDiff_eval R).of_le (by norm_cast)).comp h1).contDiffAt
    exact (contDiffAt_const.mul ((h2.norm ℝ hr₀).log (norm_ne_zero_iff.2 hr₀))).sub
      (contDiffAt_const.mul (ContDiffAt.comp (g := u) (z p₀) ((F.contDiffAt_potential hm hu
        (p := ⟨p₀, hirr₀⟩) hbase₀).1.of_le (by norm_cast)) h1.contDiffAt))
  have key := eventually_exists_peak hz hr hz0 (fun p => hp₀ (Set.mem_univ p)) hf
    (fun a x q hq hrq => ?_) ?_ fun a q hq => ?_
  · let G : Set Q.Total := {p | ∃ β : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ,
      r p * β (z p) ≠ 0 ∧ ∀ q, (∀ a : ℂ, z q ≠ a • z p) → ‖r q * β (z q)‖ < ‖r p * β (z p)‖}
    refine ⟨interior (Q.proj '' G) ∩ irreducibleModuli g n d,
      isOpen_interior.inter isOpen_irreducibleModuli, ⟨Q.proj p₀, mem_interior_iff_mem_nhds.2
        ((isOpenMap_proj Q).image_mem_nhds key), hirr₀⟩, Set.inter_subset_right, fun x hx => ?_⟩
    obtain ⟨p, ⟨β, hβ0, hβ⟩, rfl⟩ := interior_subset hx.1
    refine ⟨⟨l + 1, l.succ_pos⟩, fun q => r q * β (z q), ?_, p, rfl, hβ0,
      fun q hq => hβ q fun a ha => hq (hF p q a (congrArg WithLp.ofLp ha))⟩
    have h1 : ∀ q, β (z q) = MvPolynomial.eval (F.toFun q) (∑ i, MvPolynomial.C
        (β (WithLp.toLp 2 fun j => if i = j then 1 else 0)) * MvPolynomial.X i) := fun q => by
      rw [map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine (LinearMap.pi_apply_eq_sum_univ (β.toLinearMap ∘ₗ
        (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toLinearMap) (F.toFun q)).trans ?_
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [h1, r, ← map_mul]
    exact F.eval_mem_globalSections (k := ⟨l + 1, l.succ_pos⟩) (hRl.mul
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i))
  · obtain ⟨ha, hxa⟩ := hx x a q hq
    have ha' := norm_pos_iff.2 ha
    have hq' := norm_pos_iff.2 hrq
    have h1 : MvPolynomial.eval (a⁻¹ • F.toFun q) R = a⁻¹ ^ l * r q :=
      eval_smul_of_isHomogeneous hRl _ _
    simp only [f, hxa, hu, h1, norm_mul, norm_pow, norm_inv]
    rw [Real.log_mul (by positivity) hq'.ne', Real.log_pow, Real.log_inv,
      ← Real.exp_log (x := (‖a‖ * ‖r q‖) ^ 2) (by positivity),
      Real.log_pow, Real.log_mul ha'.ne' hq'.ne']
    congr 1
    push_cast
    ring
  · filter_upwards [hc.continuousAt.eventually_ne hr₀, continuousAt_id.eventually_ne (hz0 p₀)] with
      x h1 h2
    obtain ⟨a, q, hq⟩ := F.exists_eq_smul hm x.ofLp
    have ha : a ≠ 0 := fun h0 => h2 (congrArg (WithLp.toLp 2) (hq.trans (by rw [h0, zero_smul])))
    refine ⟨a⁻¹, q, ?_, fun h0 => h1 ?_⟩
    · rw [show x = a • z q from congrArg (WithLp.toLp 2) hq, smul_smul, inv_mul_cancel₀ ha,
        one_smul]
    · rw [hq, eval_smul_of_isHomogeneous hRl, show MvPolynomial.eval (F.toFun q) R = 0 from h0,
        mul_zero]
  · rw [hrz a p₀ q hq]
    exact mul_ne_zero (pow_ne_zero _ (hx _ a q hq).1) hr₀

/-- **Peaks**: there is an open set of irreducible points such that every open set that meets it
contains one of its points at which some holomorphic section of some level is larger than anywhere
outside the set. -/
theorem exists_peaks : ∃ V : Set (SpecialUnitaryModuli g n d), IsOpen V ∧ V.Nonempty ∧
    V ⊆ irreducibleModuli g n d ∧ ∀ U, IsOpen U → (U ∩ V).Nonempty →
      ∃ k, ∃ s ∈ Q.globalSections k h hh, ∃ (x : Q.Total) (r : ℝ), Q.proj x ∈ U ∩ V ∧ 0 ≤ r ∧
        r < ‖s x‖ ∧ ∀ y, Q.proj y ∉ U → ‖s y‖ ≤ r := by
  obtain ⟨V, hV, hne, hirr, h1⟩ := F.exists_isOpen_forall_norm_lt hm hF
  refine ⟨V, hV, hne, hirr, fun U hU ⟨x, hxU, hxV⟩ => ?_⟩
  obtain ⟨k, s, hs, p, rfl, hp0, hp⟩ := h1 x hxV
  have hK : IsCompact (Q.proj ⁻¹' Uᶜ) :=
    (hU.isClosed_compl.preimage Q.isQuotientMap_proj.continuous).isCompact
  rcases (Q.proj ⁻¹' Uᶜ).eq_empty_or_nonempty with h2 | h2
  · exact ⟨k, s, hs, p, 0, ⟨hxU, hxV⟩, le_rfl, norm_pos_iff.2 hp0, fun y hy => (h2.le hy).elim⟩
  · obtain ⟨q, hq, hqm⟩ := hK.exists_isMaxOn h2 hs.1.norm.continuousOn
    exact ⟨k, s, hs, p, ‖s q‖, ⟨hxU, hxV⟩, norm_nonneg _, hp q fun e => hq (e ▸ hxU),
      fun y hy => hqm hy⟩

end ProjectiveFrame

end FurtherTheory.Faithful
