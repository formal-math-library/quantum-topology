import Canon.Lemmas.Hyperbolic.FrameFlow.Casimir
import Canon.Lemmas.Hyperbolic.FrameFlow.Gaussian
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Horospherical averages

For a kernel `k` on `ℂ`, `horo k x` is the average of the translates of `x` by lower unitriangular
elements, weighted by `k`. With heat kernels they form a semigroup that the flow rescales.
-/

noncomputable section

open MeasureTheory Matrix Complex
open scoped RealInnerProductSpace Topology Real

namespace Hyperbolic.FrameFlow.SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SmoothRep E)

/-- The average of the translates of `x` along the lower horosphere, weighted by `k`. -/
def horo (k : ℂ → ℝ) (x : E) : E :=
  ∫ z, k z • S.rep (lower z) x

/-- The average against the heat kernel of parameter `r`. -/
def heat (r : ℝ) (x : E) : E :=
  S.horo (gauss r) x

lemma continuous_rep_lower (x : E) : Continuous fun z => S.rep (lower z) x :=
  (S.continuous_rep x).comp continuous_lower

variable [CompleteSpace E]

lemma integrable_horo {k : ℂ → ℝ} (hk : Integrable k) (x : E) :
    Integrable fun z => k z • S.rep (lower z) x :=
  hk.smul_bdd ‖x‖ (S.continuous_rep_lower x).aestronglyMeasurable
    (.of_forall fun z => (S.norm_rep _ _).le)

lemma norm_horo_le {k : ℂ → ℝ} (hk : Integrable k) (x : E) :
    ‖S.horo k x‖ ≤ (∫ z, |k z|) * ‖x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, norm_rep, Real.norm_eq_abs, integral_mul_const]

/-- Averaging against an integrable kernel as a continuous linear map. -/
def horoCLM {k : ℂ → ℝ} (hk : Integrable k) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := S.horo k
      map_add' := fun x y => by
        simp only [horo, map_add, smul_add]
        exact integral_add (S.integrable_horo hk x) (S.integrable_horo hk y)
      map_smul' := fun r x => by
        simp only [horo, map_smul, RingHom.id_apply, smul_comm _ r, integral_smul] }
    (∫ z, |k z|) (S.norm_horo_le hk)

@[simp] lemma horoCLM_apply {k : ℂ → ℝ} (hk : Integrable k) (x : E) :
    S.horoCLM hk x = S.horo k x := rfl

lemma horo_sub {k : ℂ → ℝ} (hk : Integrable k) (x y : E) :
    S.horo k (x - y) = S.horo k x - S.horo k y := (S.horoCLM hk).map_sub x y

lemma horo_add {k : ℂ → ℝ} (hk : Integrable k) (x y : E) :
    S.horo k (x + y) = S.horo k x + S.horo k y := (S.horoCLM hk).map_add x y

lemma horo_smul {k : ℂ → ℝ} (hk : Integrable k) (r : ℝ) (x : E) :
    S.horo k (r • x) = r • S.horo k x := (S.horoCLM hk).map_smul r x

lemma horo_kernel_sub {k l : ℂ → ℝ} (hk : Integrable k) (hl : Integrable l) (x : E) :
    S.horo (fun z => k z - l z) x = S.horo k x - S.horo l x := by
  simp only [horo, sub_smul]
  exact integral_sub (S.integrable_horo hk x) (S.integrable_horo hl x)

lemma horo_const_mul (k : ℂ → ℝ) (r : ℝ) (x : E) :
    S.horo (fun z => r * k z) x = r • S.horo k x := by
  simp only [horo, mul_smul, integral_smul]

/-- Composition of averages is convolution of kernels. -/
lemma horo_horo {k l m : ℂ → ℝ} (hk : Integrable k) (hl : Integrable l)
    (hm : ∀ z, ∫ u, k u * l (z - u) = m z) (x : E) :
    S.horo k (S.horo l x) = S.horo m x := by
  have hinner : ∀ u, S.rep (lower u) (S.horo l x) = ∫ z, l (z - u) • S.rep (lower z) x := fun u => by
    have h := (S.rep (lower u)).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      (S.integrable_horo hl x)
    rw [← integral_sub_right_eq_self _ u] at h
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, ← rep_mul_apply, ← lower_add, add_sub_cancel] at h
    exact h.symm
  have hint : Integrable (Function.uncurry fun u z : ℂ => k u • l (z - u) • S.rep (lower z) x) := by
    have h := ((hk.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hl).swap).smul_bdd
      (f := fun p : ℂ × ℂ => S.rep (lower p.2) x) ‖x‖
      ((S.continuous_rep_lower x).comp continuous_snd).aestronglyMeasurable
      (.of_forall fun p => (S.norm_rep _ _).le)
    refine h.congr (.of_forall fun p => ?_)
    simp [Function.uncurry, mul_smul]
  calc S.horo k (S.horo l x) = ∫ u, ∫ z, k u • l (z - u) • S.rep (lower z) x := by
        simp only [horo] at hinner ⊢
        simp only [hinner, ← integral_smul]
    _ = ∫ z, ∫ u, k u • l (z - u) • S.rep (lower z) x := integral_integral_swap hint
    _ = S.horo m x := by
        simp only [horo, smul_smul, integral_smul_const, hm]

/-- Translating the vector translates the kernel. -/
lemma horo_rep_lower (k : ℂ → ℝ) (s : ℂ) (x : E) :
    S.horo k (S.rep (lower s) x) = S.horo (fun z => k (z - s)) x := by
  simp only [horo, ← rep_mul_apply, ← lower_add]
  exact (integral_sub_right_eq_self _ s).symm.trans (by simp)

/-- Averages commute with lower translations. -/
lemma rep_lower_horo {k : ℂ → ℝ} (hk : Integrable k) (s : ℂ) (x : E) :
    S.rep (lower s) (S.horo k x) = S.horo k (S.rep (lower s) x) := by
  have h := (S.rep (lower s)).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    (S.integrable_horo hk x)
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    map_smul, ← rep_mul_apply, ← lower_add] at h
  simp only [horo, ← rep_mul_apply, ← lower_add, ← h, add_comm s]

/-- The heat averages form a semigroup. -/
lemma heat_heat {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : E) :
    S.heat σ (S.heat τ x) = S.heat (σ + τ) x := by
  refine S.horo_horo (integrable_gauss hσ) (integrable_gauss hτ) (fun z => ?_) x
  simpa using integral_re_pow_mul_gauss_mul_gauss hσ hτ (n := 0) (by norm_num) 1 z

lemma norm_heat_le {r : ℝ} (hr : 0 < r) (x : E) : ‖S.heat r x‖ ≤ ‖x‖ := by
  refine (S.norm_horo_le (integrable_gauss hr) x).trans_eq ?_
  simp only [abs_of_nonneg (gauss_nonneg hr.le _), integral_gauss hr, one_mul]

lemma norm_heat_mono {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (x : E) :
    ‖S.heat τ x‖ ≤ ‖S.heat σ x‖ := by
  rcases hστ.eq_or_lt with rfl | h
  · rfl
  · have := S.heat_heat (sub_pos.2 h) hσ x
    rw [sub_add_cancel] at this
    exact this ▸ S.norm_heat_le (sub_pos.2 h) _

/-- The flow rescales the heat parameter. -/
lemma heat_rep_flow (r t : ℝ) (x : E) :
    S.heat r (S.rep (flow t) x) = S.rep (flow t) (S.heat (r * Real.exp (2 * t)) x) := by
  have hc : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hpt : ∀ z, gauss r z • S.rep (lower z) (S.rep (flow t) x) =
      Real.exp t ^ 2 • S.rep (flow t) (gauss (r * Real.exp (2 * t)) ((Real.exp t : ℂ) * z) •
        S.rep (lower ((Real.exp t : ℂ) * z)) x) := fun z => by
    rw [gauss_real_mul _ hc, show (Real.exp t) ^ 2 = Real.exp (2 * t) by
      rw [two_mul, Real.exp_add, sq], mul_div_cancel_right₀ _ (Real.exp_pos _).ne', map_smul,
      smul_smul, mul_div_cancel₀ _ (Real.exp_pos _).ne', ← rep_mul_apply, ← rep_mul_apply,
      lower_mul_flow]
  simp only [heat, horo, hpt, integral_smul]
  simp only [← Complex.real_smul]
  rw [Measure.integral_comp_smul (μ := (volume : Measure ℂ))
    (fun w => S.rep (flow t) (gauss (r * Real.exp (2 * t)) w • S.rep (lower w) x)),
    Complex.finrank_real_complex, smul_smul, abs_inv, abs_pow, sq_abs, mul_inv_cancel₀
    (pow_ne_zero _ hc), one_smul]
  exact (S.rep (flow t)).toContinuousLinearEquiv.integral_comp_comm _

/-- Heat averages commute with rotations. -/
lemma heat_rep_rot (r θ : ℝ) (x : E) :
    S.heat r (S.rep (rot θ) x) = S.rep (rot θ) (S.heat r x) := by
  set a : Circle := Circle.exp θ with ha
  have hpt : ∀ z, gauss r z • S.rep (lower z) (S.rep (rot θ) x) =
      S.rep (rot θ) (gauss r (_root_.rotation a z) • S.rep (lower (_root_.rotation a z)) x) :=
    fun z => by
      rw [map_smul, ← rep_mul_apply, ← rep_mul_apply, rot_mul_lower, rotation_apply,
        gauss_mul_of_norm_eq_one _ (Circle.norm_coe a), ha, Circle.coe_exp, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp only [heat, horo, hpt]
  have hrot : MeasurePreserving (_root_.rotation a : ℂ → ℂ) volume volume :=
    (_root_.rotation a).measurePreserving
  rw [hrot.integral_comp (_root_.rotation a).toHomeomorph.measurableEmbedding
    (fun w => S.rep (rot θ) (gauss r w • S.rep (lower w) x))]
  exact (S.rep (rot θ)).toContinuousLinearEquiv.integral_comp_comm _

/-- Heat averages are self-adjoint. -/
lemma inner_heat {r : ℝ} (hr : 0 < r) (x y : E) : ⟪S.heat r x, y⟫ = ⟪x, S.heat r y⟫ := by
  have hk := S.integrable_horo (integrable_gauss hr)
  calc ⟪S.heat r x, y⟫ = ∫ z, ⟪y, gauss r z • S.rep (lower z) x⟫ := by
        rw [real_inner_comm, integral_inner (hk x)]; rfl
    _ = ∫ z, ⟪x, gauss r (-z) • S.rep (lower (-z)) y⟫ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [real_inner_smul_right, gauss_neg, lower_neg]
        rw [real_inner_comm, inner_rep_left]
    _ = ∫ z, ⟪x, gauss r z • S.rep (lower z) y⟫ :=
        integral_neg_eq_self (fun z => ⟪x, gauss r z • S.rep (lower z) y⟫) _
    _ = _ := integral_inner (hk y) x

/-- A polynomial kernel of degree at most two splits off a heat average. -/
lemma horo_re_pow_gauss_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {n : ℕ} (hn : n ≤ 2) (a : ℂ)
    (x : E) :
    S.horo (fun z => (a * z ^ n).re * gauss (σ + τ) z) x =
      ((σ + τ) / σ) ^ n • S.horo (fun z => (a * z ^ n).re * gauss σ z) (S.heat τ x) := by
  have hint : Integrable fun z : ℂ => (a * z ^ n).re * gauss σ z := by
    refine ((integrable_pow_mul_gauss hσ hn).const_mul a).re.congr (.of_forall fun z => ?_)
    simp [← mul_assoc, mul_re]
  rw [heat, S.horo_horo hint (integrable_gauss hτ)
    (fun z => integral_re_pow_mul_gauss_mul_gauss hσ hτ hn a z) x, horo_const_mul, smul_smul,
    ← mul_pow, div_mul_div_comm, mul_comm σ, div_self (by positivity), one_pow, one_smul]

/-- A heat average of a lower translate differs little from the average. -/
lemma norm_heat_rep_lower_sub_le {r : ℝ} (hr : 0 < r) (s : ℂ) (x : E) :
    ‖S.heat r (S.rep (lower s) x) - S.heat r x‖ ≤
      ‖s‖ / r * (12 * √r + 4 * ‖s‖) * ‖x‖ := by
  have h0 := integrable_gauss hr
  rw [heat, heat, horo_rep_lower, ← S.horo_kernel_sub (h0.comp_sub_right s) h0]
  exact (S.norm_horo_le ((h0.comp_sub_right s).sub h0) x).trans
    (mul_le_mul_of_nonneg_right (integral_abs_gauss_sub_translate_le hr s) (norm_nonneg x))

/-- Dependence of the heat average on its parameter. -/
lemma norm_heat_sub_heat_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (x : E) :
    ‖S.heat c x - S.heat r x‖ ≤ |c⁻¹ - r⁻¹| * (c + 4 * c ^ 2 / r + 4 * r) * ‖x‖ := by
  rw [heat, heat, ← S.horo_kernel_sub (integrable_gauss hc) (integrable_gauss hr)]
  exact (S.norm_horo_le ((integrable_gauss hc).sub (integrable_gauss hr)) x).trans
    (mul_le_mul_of_nonneg_right (integral_abs_gauss_sub_param_le hc hr) (norm_nonneg x))

/-- A heat average of a smooth vector is close to it for small parameters. -/
lemma norm_heat_sub_self_le {r : ℝ} (hr : 0 < r) (v : S.dom) :
    ‖S.heat r (v : E) - v‖ ≤
      3 * √r * (‖(S.deriv fMat v : E)‖ + ‖(S.deriv (I • fMat) v : E)‖) := by
  set K := ‖(S.deriv fMat v : E)‖ + ‖(S.deriv (I • fMat) v : E)‖
  have hconst : ∫ z, gauss r z • (v : E) = v := by
    rw [integral_smul_const, integral_gauss hr, one_smul]
  have hi := S.integrable_horo (integrable_gauss hr) (v : E)
  calc ‖S.heat r (v : E) - v‖
      = ‖∫ z, (gauss r z • S.rep (lower z) (v : E) - gauss r z • (v : E))‖ := by
        rw [integral_sub hi ((integrable_gauss hr).smul_const _), hconst]; rfl
    _ ≤ ∫ z, ‖z‖ * gauss r z * K := by
        refine norm_integral_le_of_norm_le ((integrable_norm_mul_gauss hr).mul_const K)
          (.of_forall fun z => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gauss_nonneg hr.le z), mul_comm ‖z‖,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (S.norm_rep_lower_sub_le z v) (gauss_nonneg hr.le z)
    _ ≤ 3 * √r * K := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (integral_norm_mul_gauss_le hr) (by positivity)

/-- A polynomially weighted average of a lower derivative is bounded by a shorter heat average. -/
lemma exists_norm_horo_deriv_fMat_le {n : ℕ} (hn : n ≤ 2) (a w : ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ v : S.dom,
      ‖S.horo (fun z => (a * z ^ n).re * gauss 1 z) (S.deriv (w • fMat) v : E)‖ ≤
        C * ‖S.heat (1 / 2) (v : E)‖ := by
  have hk : ∀ r : ℝ, 0 < r → Integrable fun z : ℂ => (a * z ^ n).re * gauss r z := fun r hr =>
    ((integrable_pow_mul_gauss hr hn).const_mul a).re.congr
      (.of_forall fun z => by simp [← mul_assoc, mul_re])
  set B := ∫ z : ℂ, |(a * z ^ n).re * gauss (1 / 4) z| with hB
  refine ⟨4 ^ n * B * (4 * ‖w‖ * (6 + 4 * ‖w‖)), by positivity, fun v => ?_⟩
  set k := fun z : ℂ => (a * z ^ n).re * gauss 1 z
  have hlim := ((S.horoCLM (hk 1 one_pos)).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_lower w v)).tendsto_slope_zero_right.norm
  simp only [zero_add, horoCLM_apply, ofReal_zero, zero_mul, lower_zero, rep_one_apply,
    Function.comp_apply] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [norm_smul, ← S.horo_sub (hk 1 one_pos), Real.norm_eq_abs, abs_inv, abs_of_pos hs.1,
    inv_mul_le_iff₀ hs.1]
  have e : (1 : ℝ) = 1 / 4 + 3 / 4 := by norm_num
  have hsplit : ∀ y : E, S.horo k y = (4 : ℝ) ^ n • S.horo (fun z => (a * z ^ n).re *
      gauss (1 / 4) z) (S.heat (1 / 4) (S.heat (1 / 2) y)) := fun y => by
    rw [S.heat_heat (by norm_num) (by norm_num), show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num]
    simp only [k]
    rw [e, S.horo_re_pow_gauss_eq (by norm_num) (by norm_num) hn]
    norm_num
  rw [hsplit, norm_smul, norm_pow, Real.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (S.norm_horo_le (hk _ (by norm_num)) _) (by positivity)).trans ?_
  set h := S.heat (1 / 2) (v : E)
  have hdiff : S.heat (1 / 4) (S.heat (1 / 2) (S.rep (lower (s * w)) (v : E) - v)) =
      S.heat (1 / 4) (S.rep (lower (s * w)) h) - S.heat (1 / 4) h := by
    simp only [heat, S.horo_sub (integrable_gauss (by norm_num : (0:ℝ) < 1 / 2)),
      S.horo_sub (integrable_gauss (by norm_num : (0:ℝ) < 1 / 4))]
    simp only [h, heat, S.rep_lower_horo (integrable_gauss (by norm_num : (0:ℝ) < 1 / 2))]
  rw [hdiff, ← hB, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (S.norm_heat_rep_lower_sub_le (by norm_num) _ h)
    (by positivity)).trans ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1.le,
    show √(1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
  have : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hs.2
  calc 4 ^ n * B * (s * ‖w‖ / (1 / 4) * (12 * (1 / 2) + 4 * (s * ‖w‖)) * ‖h‖)
      ≤ 4 ^ n * B * (s * ‖w‖ / (1 / 4) * (6 + 4 * ‖w‖) * ‖h‖) := by
        have h0 : 0 ≤ s * ‖w‖ := mul_nonneg hs.1.le (norm_nonneg w)
        gcongr
        norm_num
    _ = _ := by ring

end Hyperbolic.FrameFlow.SmoothRep
