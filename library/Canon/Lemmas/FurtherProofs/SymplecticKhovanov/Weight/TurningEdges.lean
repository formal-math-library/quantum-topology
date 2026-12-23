/-
Bounds for functions that are holomorphic up to edges along which their argument turns slowly.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Functions with turning edges

Let a function be holomorphic, where it is large, up to straight edges of its domain.  If along an
edge its argument turns slowly, or by an angle that depends on its modulus only, it is bounded by
its values on the rest of the frontier.

## Main definition

* `SymplecticKhovanov.IsTurning f κ l z`: the argument along an edge.

## Main results

* `SymplecticKhovanov.norm_le_of_isTurning`: domains with one edge, along which the angle grows
  slowly.
* `SymplecticKhovanov.norm_le_of_isTurning_strip`: domains between two edges.
-/

open Set Filter Topology Complex

noncomputable section

namespace SymplecticKhovanov

variable {K : Set ℂ} {f g : ℂ → ℂ} {a b R A s : ℝ}

/-- Along the vertical line through `z` the argument of `f` is constant but for a turn by the angle
`κ`, or by the part of this angle that the function `l` of the modulus gives. -/
def IsTurning (f : ℂ → ℂ) (κ l : ℝ → ℝ) (z : ℂ) : Prop :=
  ∃ c : ℂ, ∀ᶠ y : ℝ in 𝓝 z.im, f (z.re + y * I) =
    ‖f (z.re + y * I)‖ * c * exp (-(κ y * l ‖f (z.re + y * I)‖ : ℝ) * I)

/-- A function that is holomorphic at inner points takes its largest modulus at another point. -/
theorem exists_norm_le_of_isLocalMaxOn {P : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hg : ContinuousOn g K) (h : ∀ z ∈ K, z ∉ P → IsLocalMaxOn (norm ∘ g) K z →
      ∀ᶠ w in 𝓝 z, w ∈ K ∧ DifferentiableAt ℂ g w) :
    ∃ z₁ ∈ K, z₁ ∈ P ∧ ∀ z ∈ K, ‖g z‖ ≤ ‖g z₁‖ := by
  obtain ⟨z₀, hz₀, h1⟩ := hK.exists_isMaxOn hne hg.norm
  obtain ⟨z₁, ⟨hz₁, h2⟩, h3⟩ := (hK.of_isClosed_subset
    (hg.norm.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left).exists_isMinOn (s := K ∩ (fun w => ‖g w‖) ⁻¹' {‖g z₀‖}) ⟨z₀, hz₀, rfl⟩
        continuous_re.continuousOn
  have h4 (w) (hw : w ∈ K) : ‖g w‖ ≤ ‖g z₁‖ := (h1 hw).trans_eq h2.symm
  refine ⟨z₁, hz₁, by_contra fun hP => ?_, h4⟩
  have h5 := h z₁ hz₁ hP (eventually_mem_nhdsWithin.mono h4)
  have h6 : ∀ᶠ w in 𝓝 z₁, g w = g z₁ := eventually_eq_of_isLocalMax_norm
    (h5.mono fun w hw => hw.2) (h5.mono fun w hw => h4 w hw.1)
  have h7 : Tendsto (fun t : ℝ => z₁ - t) (𝓝[>] 0) (𝓝 z₁) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h8, h9⟩, ht⟩ := ((h7.eventually (h5.and h6)).and self_mem_nhdsWithin).exists
  have h10 := h3 ⟨h8.1, by simpa [h9] using h2⟩
  simp at h10
  linarith [show 0 < t from ht]

/-- A function whose modulus is largest at a point of the edge of a half plane does not grow from
there inwards, and is stationary along the edge. -/
theorem edge_of_isLocalMaxOn {g' z : ℂ}
    (hg : HasDerivWithinAt g g' {w | 0 ≤ s * (w.re - z.re)} z)
    (h : IsLocalMaxOn (norm ∘ g) {w | 0 ≤ s * (w.re - z.re)} z) (h0 : g z ≠ 0) :
    (g' / g z).im = 0 ∧ s * (g' / g z).re ≤ 0 := by
  have h1 : IsLocalMaxOn (fun w => (g w / g z).re) {w | 0 ≤ s * (w.re - z.re)} z :=
    h.mono fun w hw => by
      simp only [div_self h0, one_re]
      refine (re_le_norm _).trans ?_
      rw [norm_div]
      exact div_le_one_of_le₀ hw (norm_nonneg _)
  have h2 : HasFDerivWithinAt (fun w => (g w / g z).re) (reCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (g' / g z)).restrictScalars ℝ))
        {w | 0 ≤ s * (w.re - z.re)} z :=
    reCLM.hasFDerivAt.comp_hasFDerivWithinAt z
      (((hg.div_const (g z)).hasFDerivWithinAt).restrictScalars ℝ)
  have h3 (y : ℂ) (hy : 0 ≤ s * y.re) : (y * (g' / g z)).re ≤ 0 := by
    refine h1.hasFDerivWithinAt_nonpos h2 (mem_posTangentConeAt_of_segment_subset ?_)
    rintro w ⟨t, t', ht, ht', htt, rfl⟩
    have h4 : s * ((t • z + t' • (z + y)).re - z.re) = t' * (s * y.re) := by
      simp only [add_re, real_smul, re_ofReal_mul]
      linear_combination s * z.re * htt
    exact h4.ge.trans' (mul_nonneg ht' hy)
  have h4 := h3 s (by simpa using mul_self_nonneg s)
  have h5 := h3 I (by simp)
  have h6 := h3 (-I) (by simp)
  simp only [re_ofReal_mul, neg_mul, neg_re, I_mul_re] at h4 h5 h6
  exact ⟨by linarith, h4⟩

/-- The logarithmic derivative at a turning edge. -/
theorem IsTurning.re_div_eq {κ l : ℝ → ℝ} {z f' : ℂ} (h : IsTurning f κ l z)
    (hf : HasDerivWithinAt f f' {w | 0 ≤ s * (w.re - z.re)} z) (h0 : f z ≠ 0)
    {κ' l' : ℝ} (hκ : HasDerivAt κ κ' z.im) (hl : HasDerivAt l l' ‖f z‖) :
    (f' / f z).re = κ z.im * l' * ‖f z‖ * (f' / f z).im - κ' * l ‖f z‖ := by
  obtain ⟨c, hc⟩ := h
  set γ : ℝ → ℂ := fun y => f (z.re + y * I) with hγ
  have hz : γ z.im = f z := congrArg f (re_add_im z)
  obtain ⟨q, hq⟩ : ∃ q, q = f' / f z := ⟨_, rfl⟩
  have hf' : f' = q * f z := by rw [hq, div_mul_cancel₀ _ h0]
  have h1 : HasDerivAt γ (q * f z * I) z.im := by
    have h1 : HasDerivAt (fun y : ℝ => (z.re + y * I : ℂ)) I z.im := by
      simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    have h2 : HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ)
        {w | 0 ≤ s * (w.re - z.re)} (z.re + z.im * I) := by
      rw [re_add_im]
      exact hf.hasFDerivWithinAt.restrictScalars ℝ
    have h3 := h2.comp_hasDerivWithinAt z.im h1.hasDerivWithinAt (s := univ) fun y _ => by simp
    exact (hasDerivWithinAt_univ.1 h3).congr_deriv (by simp [hf', mul_comm])
  have h2 : HasDerivAt (fun y => ‖γ y‖) (-‖f z‖ * q.im) z.im := by
    have h3 := ((HasDerivAt.norm_sq h1).sqrt (by simpa [hz] using h0)).congr_deriv
      (g' := -‖f z‖ * q.im) (by
        have h4 : q * f z * I * starRingEnd ℂ (f z) = (‖f z‖ ^ 2 : ℝ) * (q * I) := by
          rw [ofReal_pow, ← conj_mul']
          ring
        have h5 := (norm_pos_iff.2 h0).ne'
        have h6 : inner ℝ (γ z.im) (q * f z * I) = -‖f z‖ ^ 2 * q.im := by
          rw [hz, Complex.inner, h4, re_ofReal_mul, mul_I_re]
          ring
        rw [h6, hz, Real.sqrt_sq (norm_nonneg _)]
        field_simp)
    simpa using h3
  have h3 : HasDerivAt (fun y => (-(κ y * l ‖γ y‖ : ℝ) * I : ℂ))
      (-(κ' * l ‖f z‖ + κ z.im * (l' * (-‖f z‖ * q.im)) : ℝ) * I) z.im := by
    have h4 := hκ.mul (HasDerivAt.comp z.im (hz ▸ hl) h2)
    simpa [hz] using h4.ofReal_comp.neg.mul_const I
  have h4 := h1.unique (((h2.ofReal_comp.mul_const c).mul h3.cexp).congr_of_eventuallyEq hc)
  have h5 : f z = ‖f z‖ * c * exp (-(κ z.im * l ‖f z‖ : ℝ) * I) := by
    have h5 := hc.self_of_nhds
    rwa [re_add_im] at h5
  rw [hz] at h4
  have h6 : (‖f z‖ : ℂ) ≠ 0 := by simpa using h0
  have h7 : q * I = -q.im - (κ' * l ‖f z‖ + κ z.im * (l' * (-‖f z‖ * q.im)) : ℝ) * I := by
    refine mul_left_cancel₀ h0 ?_
    push_cast at h4 h5 ⊢
    linear_combination h4 - (-q.im - (κ' * l ‖f z‖ + κ z.im * (l' * (-‖f z‖ * q.im))) * I) * h5
  have h8 := congrArg im h7
  simp at h8
  rw [← hq]
  linarith

/-- A function that is holomorphic where it is large, up to edges, times an exponential whose
modulus is stationary along the edges.  If the product gets larger from the edges inwards, its
modulus is largest at a point where the function is not large. -/
private theorem exists_norm_mul_le (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K)
    (hR : 0 ≤ R) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (H : ∀ z ∈ K, R < ‖f z‖ → (∀ᶠ w in 𝓝 z, w ∈ K ∧ DifferentiableAt ℂ f w) ∨
      ∃ s f', (∀ᶠ w in 𝓝[{w | 0 ≤ s * (w.re - z.re)}] z, w ∈ K) ∧
        HasDerivWithinAt f f' {w | 0 ≤ s * (w.re - z.re)} z ∧ (deriv h z).im = 0 ∧
          ((f' / f z).im = 0 → 0 < s * ((f' / f z).re + (deriv h z).re))) :
    ∃ z₁ ∈ K, ‖f z₁‖ ≤ R ∧
      ∀ z ∈ K, ‖f z‖ * Real.exp (h z).re ≤ ‖f z₁‖ * Real.exp (h z₁).re := by
  obtain ⟨z₁, hz₁, h1, h2⟩ := exists_norm_le_of_isLocalMaxOn (g := fun w => f w * exp (h w))
    (P := {w | ‖f w‖ ≤ R}) hK hne (hf.mul hh.continuous.cexp.continuousOn) fun z hz hlt hmax => by
      refine Eventually.mono ((H z hz (not_le.1 hlt)).resolve_right
        fun ⟨s, f', h1, h2, h3, h4⟩ => ?_) fun w hw => ⟨hw.1, hw.2.mul (hh w).cexp⟩
      have h0 : f z ≠ 0 := norm_pos_iff.1 (hR.trans_lt (not_le.1 hlt))
      obtain ⟨h5, h6⟩ := edge_of_isLocalMaxOn (g := fun w => f w * exp (h w))
        (h2.mul (hh z).hasDerivAt.cexp.hasDerivWithinAt) (hmax.filter_mono (nhdsWithin_le_iff.2 h1))
          (mul_ne_zero h0 (exp_ne_zero _))
      have h7 : (f' * exp (h z) + f z * (exp (h z) * deriv h z)) / (f z * exp (h z)) =
          f' / f z + deriv h z := by
        have := exp_ne_zero (h z)
        field_simp
      rw [h7, add_im, h3, add_zero] at h5
      rw [h7, add_re] at h6
      exact (h4 h5).not_ge h6
  exact ⟨z₁, hz₁, h1, by simpa [norm_exp] using h2⟩

/-- **Functions with a turning edge.**  Where the function is larger than `R` it is holomorphic,
inside or at an edge on the left.  Along the edge its argument turns by a part of an angle that does
not grow faster than `A`. -/
theorem norm_le_of_isTurning (hK : IsCompact K) (hf : ContinuousOn f K) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ z ∈ K, z.re ≤ b) {κ l : ℝ → ℝ} (hκ : Differentiable ℝ κ) (hκA : ∀ y, deriv κ y ≤ A)
    (hl : Differentiable ℝ l) (hl' : ∀ r, l r ∈ Icc 0 1)
    (h : ∀ z ∈ K, R < ‖f z‖ → (∀ᶠ w in 𝓝 z, w ∈ K ∧ DifferentiableAt ℂ f w) ∨
      (∀ᶠ w in 𝓝[{w | z.re ≤ w.re}] z, w ∈ K) ∧ DifferentiableWithinAt ℂ f {w | z.re ≤ w.re} z ∧
        IsTurning f κ l z) {z : ℂ} (hz : z ∈ K) : ‖f z‖ ≤ R * Real.exp (A * (b - z.re)) := by
  have key (c : ℝ) (hc : A < c) : ‖f z‖ ≤ R * Real.exp (c * (b - z.re)) := by
    obtain ⟨z₁, hz₁, h1, h2⟩ := exists_norm_mul_le (h := fun w => c * w) hK ⟨z, hz⟩ hf hR
      (by fun_prop) fun z hz hlt => (h z hz hlt).imp_right fun ⟨h1, h2, h3⟩ => by
        have hs : {w : ℂ | z.re ≤ w.re} = {w | 0 ≤ 1 * (w.re - z.re)} := by simp
        rw [hs] at h1 h2
        have h4 := h3.re_div_eq h2.hasDerivWithinAt (norm_pos_iff.1 (hR.trans_lt hlt))
          (hκ _).hasDerivAt (hl _).hasDerivAt
        refine ⟨1, _, h1, h2.hasDerivWithinAt, by simp, fun h5 => ?_⟩
        rw [h4, h5]
        obtain ⟨h6, h7⟩ := hl' ‖f z‖
        have h8 := (mul_le_mul_of_nonneg_right (hκA z.im) h6).trans (mul_le_of_le_one_right hA h7)
        simp
        linarith
    have h3 := h2 z hz
    simp only [re_ofReal_mul] at h3
    calc ‖f z‖ = ‖f z‖ * Real.exp (c * z.re) * Real.exp (-(c * z.re)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ R * Real.exp (c * b) * Real.exp (-(c * z.re)) :=
          mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul h1 (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hb z₁ hz₁) (hA.trans hc.le))) (Real.exp_pos _).le hR))
              (Real.exp_pos _).le
      _ = R * Real.exp (c * (b - z.re)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  have h1 : Tendsto (fun c => R * Real.exp (c * (b - z.re))) (𝓝[>] A)
      (𝓝 (R * Real.exp (A * (b - z.re)))) :=
    (Continuous.tendsto (by fun_prop) A).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono key)

/-- **Functions between two turning edges.**  Where the function is larger than `R` it is
holomorphic, inside or at one of two edges.  Along these its argument turns by an angle that depends
on its modulus only. -/
theorem norm_le_of_isTurning_strip (hK : IsCompact K) (hf : ContinuousOn f K) (hR : 0 ≤ R)
    (hab : a < b) {l l' : ℝ → ℝ} (hl : Differentiable ℝ l) (hl' : Differentiable ℝ l')
    (h : ∀ z ∈ K, R < ‖f z‖ → (∀ᶠ w in 𝓝 z, w ∈ K ∧ DifferentiableAt ℂ f w) ∨
      (z.re = a ∧ (∀ᶠ w in 𝓝[{w | a ≤ w.re}] z, w ∈ K) ∧
        DifferentiableWithinAt ℂ f {w | a ≤ w.re} z ∧ IsTurning f 1 l z) ∨
      z.re = b ∧ (∀ᶠ w in 𝓝[{w | w.re ≤ b}] z, w ∈ K) ∧
        DifferentiableWithinAt ℂ f {w | w.re ≤ b} z ∧ IsTurning f 1 l' z) {z : ℂ} (hz : z ∈ K) :
    ‖f z‖ ≤ R := by
  obtain ⟨t, ht, htb⟩ : ∃ t : ℝ, 0 < t ∧ t * (b - a) = Real.pi :=
    ⟨_, div_pos Real.pi_pos (sub_pos.2 hab), div_mul_cancel₀ _ (sub_pos.2 hab).ne'⟩
  have htb' : (t * (b - a) : ℂ) = Real.pi := by exact_mod_cast htb
  have hc : Continuous fun w : ℂ => sin (t * (b - w)) := by fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have key (ε : ℝ) (hε : 0 < ε) : ‖f z‖ ≤ R * Real.exp (2 * (ε * M)) := by
    have hd (w : ℂ) : HasDerivAt (fun w : ℂ => ε * sin (t * (b - w)))
        (-(ε * t * cos (t * (b - w)))) w := by
      have h1 := ((((hasDerivAt_id w).const_sub (b : ℂ)).const_mul (t : ℂ)).csin).const_mul (ε : ℂ)
      exact h1.congr_deriv (by simp; ring)
    obtain ⟨z₁, hz₁, h1, h2⟩ := exists_norm_mul_le (h := fun w => ε * sin (t * (b - w))) hK ⟨z, hz⟩
      hf hR (fun w => (hd w).differentiableAt) fun z hz hlt => (h z hz hlt).imp_right fun h1 => by
        have h0 : f z ≠ 0 := norm_pos_iff.1 (hR.trans_lt hlt)
        have h2 := mul_pos (mul_pos hε ht) (Real.cosh_pos (t * z.im))
        rw [(hd z).deriv]
        obtain ⟨rfl, h3, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩ := h1
        · have hs : {w : ℂ | z.re ≤ w.re} = {w | 0 ≤ 1 * (w.re - z.re)} := by simp
          rw [hs] at h3 h4
          have h6 := h5.re_div_eq h4.hasDerivWithinAt h0 (hasDerivAt_const _ 1) (hl _).hasDerivAt
          have h7 : -(ε * t * cos (t * (b - z)) : ℂ) = (ε * t * Real.cosh (t * z.im) : ℝ) := by
            have h7 : (t * (b - z) : ℂ) = Real.pi - (t * z.im : ℝ) * I := by
              conv_lhs => rw [← re_add_im z]
              rw [← htb']
              push_cast
              ring
            rw [h7, cos_pi_sub, cos_mul_I]
            push_cast
            ring
          refine ⟨1, _, h3, h4.hasDerivWithinAt, by rw [h7, ofReal_im], fun h8 => ?_⟩
          rw [h7, h6, h8, ofReal_re]
          linarith
        · have hs : {w : ℂ | w.re ≤ z.re} = {w | 0 ≤ (-1) * (w.re - z.re)} := by simp
          rw [hs] at h3 h4
          have h6 := h5.re_div_eq h4.hasDerivWithinAt h0 (hasDerivAt_const _ 1) (hl' _).hasDerivAt
          have h7 : -(ε * t * cos (t * (z.re - z)) : ℂ) =
              (-(ε * t * Real.cosh (t * z.im)) : ℝ) := by
            have h7 : (t * (z.re - z) : ℂ) = -((t * z.im : ℝ) * I) := by
              push_cast
              linear_combination (t : ℂ) * re_add_im z
            rw [h7, cos_neg, cos_mul_I]
            push_cast
            ring
          refine ⟨-1, _, h3, h4.hasDerivWithinAt, by rw [h7, ofReal_im], fun h8 => ?_⟩
          rw [h7, h6, h8, ofReal_re]
          linarith
    have h3 := h2 z hz
    have h4 (w) (hw : w ∈ K) : |(ε * sin (t * (b - w)) : ℂ).re| ≤ ε * M := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (hM w hw) hε.le
    have h5 := (abs_le.1 (h4 z hz)).1
    have h6 := (abs_le.1 (h4 z₁ hz₁)).2
    have h7 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (norm_nonneg (f z))).trans
      (h3.trans (mul_le_mul h1 (Real.exp_le_exp.2 h6) (Real.exp_pos _).le hR))
    calc ‖f z‖ = ‖f z‖ * Real.exp (-(ε * M)) * Real.exp (ε * M) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ R * Real.exp (ε * M) * Real.exp (ε * M) :=
          mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = R * Real.exp (2 * (ε * M)) := by rw [mul_assoc, ← Real.exp_add, ← two_mul]
  have h1 : Tendsto (fun ε => R * Real.exp (2 * (ε * M))) (𝓝[>] 0) (𝓝 R) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono key)

end SymplecticKhovanov

end
