/-
The double integral of the difference of two double poles.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The double integral of the difference of two double poles

For an analytic coordinate `φ` on an interval, the double poles `ds dt / (s - t)²` and
`dφ(s) dφ(t) / (φ(s) - φ(t))²` differ by a two-form without poles.  The exponential of half of its
integral over a square is a difference quotient divided by the square root of the product of two
derivatives.

## Main definition

* `FurtherTheory.IsCoordinate`: analytic coordinates on a set of real numbers.

## Main results

* `FurtherTheory.IsCoordinate.integral_doublePole_sub`: the integral in one variable.
* `FurtherTheory.IsCoordinate.integral_integral_doublePole_sub`: the double integral.
-/

open Filter MeasureTheory Set Topology

namespace FurtherTheory

variable {φ : ℝ → ℂ} {K : Set ℝ} {a b s t : ℝ}

/-- The function `φ` is an analytic coordinate on `K`. -/
structure IsCoordinate (φ : ℝ → ℂ) (K : Set ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ φ K
  deriv_ne_zero : ∀ t ∈ K, deriv φ t ≠ 0
  injOn : InjOn φ K

/-- It is one on each smaller set. -/
theorem IsCoordinate.mono {K' : Set ℝ} (h : IsCoordinate φ K) (hK : K' ⊆ K) : IsCoordinate φ K' :=
  ⟨h.analytic.mono hK, fun t ht => h.deriv_ne_zero t (hK ht), h.injOn.mono hK⟩

/-- The difference quotients do not depend on the order of the points. -/
theorem dslope_comm (φ : ℝ → ℂ) (s t : ℝ) : dslope φ s t = dslope φ t s := by
  rcases eq_or_ne s t with rfl | h
  · rfl
  · rw [dslope_of_ne _ h, dslope_of_ne _ h.symm, slope_comm]

/-- The difference quotients of an analytic function, completed by the derivative, are analytic. -/
theorem analyticOnNhd_dslope (h : AnalyticOnNhd ℝ φ K) (hs : s ∈ K) :
    AnalyticOnNhd ℝ (dslope φ s) K := by
  intro t ht
  rcases eq_or_ne t s with rfl | hts
  · obtain ⟨p, hp⟩ := h t ht
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h0 := h t ht
    have h1 : AnalyticAt ℝ (fun x => (x - s)⁻¹ • (φ x - φ s)) t :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hts)).smul (h0.sub analyticAt_const)
    refine h1.congr ?_
    filter_upwards [dslope_eventuallyEq_slope_of_ne φ hts] with x hx
    rw [hx, slope_def_module]

/-- They are continuous in both points. -/
theorem continuousOn_dslope (h : AnalyticOnNhd ℝ φ K) :
    ContinuousOn (fun p : ℝ × ℝ => dslope φ p.1 p.2) (K ×ˢ K) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne s t with rfl | hst
  · refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    have h1 := (h s hs).hasStrictDerivAt.hasStrictFDerivAt.isLittleO.def (half_pos hε)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => deriv φ p.1) (s, s) :=
      ContinuousAt.comp (g := deriv φ) (f := Prod.fst) (h s hs).deriv.continuousAt continuousAt_fst
    have h2 := Metric.continuousAt_iff'.1 h2 ε hε
    filter_upwards [h1, h2] with ⟨x, y⟩ h1 h2
    rcases eq_or_ne x y with rfl | hxy
    · simpa using h2
    · have h3 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
      have h4 : dslope φ x y - deriv φ s = (x - y)⁻¹ • (φ x - φ y - (x - y) • deriv φ s) := by
        rw [dslope_of_ne _ hxy.symm, slope_comm, slope_def_module,
          smul_sub (x - y)⁻¹ (φ x - φ y) ((x - y) • deriv φ s),
          inv_smul_smul₀ (sub_ne_zero.2 hxy)]
      simp only [dslope_same]
      rw [dist_eq_norm, h4, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ h3]
      refine lt_of_le_of_lt (by simpa using h1) ?_
      nlinarith
  · have h1 : ContinuousAt (fun p : ℝ × ℝ => (p.2 - p.1)⁻¹ • (φ p.2 - φ p.1)) (s, t) := by
      have h2 : ContinuousAt (fun p : ℝ × ℝ => φ p.1) (s, t) :=
        (h s hs).continuousAt.comp (f := Prod.fst) continuousAt_fst
      have h3 : ContinuousAt (fun p : ℝ × ℝ => φ p.2) (s, t) :=
        (h t ht).continuousAt.comp (f := Prod.snd) continuousAt_snd
      have h4 : ContinuousAt (fun p : ℝ × ℝ => (p.2 - p.1)⁻¹) (s, t) :=
        ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 hst.symm)
      exact h4.smul (h3.sub h2)
    refine h1.congr ?_
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 ≠ p.1 :=
      (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hst.symm
    filter_upwards [h4] with p hp
    rw [dslope_of_ne _ hp, slope_def_module]

/-- They are not zero for a coordinate. -/
theorem IsCoordinate.dslope_ne_zero (h : IsCoordinate φ K) (hs : s ∈ K) (ht : t ∈ K) :
    dslope φ s t ≠ 0 := by
  rcases eq_or_ne t s with rfl | hts
  · rw [dslope_same]
    exact h.deriv_ne_zero t ht
  · rw [dslope_of_ne _ hts, slope_def_module]
    exact smul_ne_zero (inv_ne_zero (sub_ne_zero.2 hts)) (sub_ne_zero.2 (h.injOn.ne ht hs hts))

/-- The derivative of a continuous logarithm. -/
theorem hasDerivAt_of_exp_eq {L g : ℝ → ℂ} {g' : ℂ} (hL : ContinuousAt L s)
    (h : ∀ᶠ x in 𝓝 s, Complex.exp (L x) = g x) (hg : HasDerivAt g g' s) :
    HasDerivAt L (g' / g s) s := by
  have h0 := h.self_of_nhds
  have h1 : g s ≠ 0 := h0 ▸ Complex.exp_ne_zero _
  have h2 : HasDerivAt (fun x => L s + Complex.log (g x / g s)) (g' / g s) s := by
    refine (((hg.div_const (g s)).clog_real ?_).const_add (L s)).congr_deriv ?_
    · rw [div_self h1]
      exact Complex.one_mem_slitPlane
    · rw [div_self h1, div_one]
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ContinuousAt (fun x => (L x - L s).im) s :=
    Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)
  have h4 : ∀ᶠ x in 𝓝 s, (L x - L s).im ∈ Ioo (-Real.pi) Real.pi :=
    h3.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [h, h4] with x hx hx'
  rw [← hx, ← h0, ← Complex.exp_sub, Complex.log_exp hx'.1 hx'.2.le, add_sub_cancel]

/-- The difference quotients of a coordinate have a continuous logarithm. -/
theorem IsCoordinate.exists_log (h : IsCoordinate φ (Icc a b)) (hab : a ≤ b) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Complex.exp (L (s, t)) = dslope φ s t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Complex.exp ((L (s, t) - L (t, s)) / 2) = 1 := by
  set D : ℝ × ℝ → ℂ := fun p => dslope φ (projIcc a b hab p.1) (projIcc a b hab p.2) with hD
  have h1 : Continuous D := (continuousOn_dslope h.analytic).comp_continuous
    (f := fun p : ℝ × ℝ => ((projIcc a b hab p.1 : ℝ), (projIcc a b hab p.2 : ℝ)))
    (by fun_prop) fun p => ⟨Subtype.prop _, Subtype.prop _⟩
  have h2 : ∀ p, D p ≠ 0 := fun p => h.dslope_ne_zero (Subtype.prop _) (Subtype.prop _)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, h1⟩ (a₀ := 0) (Complex.exp_log (h2 0)) h2
  have hL' : ∀ p, Complex.exp (L p) = D p := congrFun hL
  refine ⟨L, L.continuous, fun s hs t ht => ?_, fun s _ t _ => ?_⟩
  · rw [hL', hD]
    simp only [projIcc_of_mem hab hs, projIcc_of_mem hab ht]
  · refine isPreconnected_univ.eq_of_sq_eq (f := fun p : ℝ × ℝ =>
      Complex.exp ((L p - L p.swap) / 2)) (g := fun _ => 1) (by fun_prop) (by fun_prop)
      (fun p _ => ?_) (fun _ => one_ne_zero) (mem_univ (s, s)) (by simp) (mem_univ (s, t))
    simp only [Pi.pow_apply, one_pow]
    rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub, hL',
      hL', hD]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [dslope_comm, div_self]
    exact h.dslope_ne_zero (Subtype.prop _) (Subtype.prop _)

/-- A primitive in `t` of the difference of the two double poles, without pole at `s`. -/
noncomputable def polePrimitive (φ : ℝ → ℂ) (s t : ℝ) : ℂ :=
  -dslope (dslope φ s) s t / dslope φ s t

/-- Off the diagonal it is minus the logarithmic derivative of the difference quotients. -/
theorem IsCoordinate.logDeriv_dslope (h : IsCoordinate φ K) (hs : s ∈ K) (ht : t ∈ K)
    (hst : s ≠ t) :
    HasDerivAt (dslope φ t) (-polePrimitive φ s t * dslope φ t s) s := by
  have h1 : (s - t : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hst
  have h1' : (t - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hst.symm
  have h2 : φ s - φ t ≠ 0 := sub_ne_zero.2 (h.injOn.ne hs ht hst)
  have h2' : φ t - φ s ≠ 0 := sub_ne_zero.2 (h.injOn.ne ht hs hst.symm)
  have hd : HasDerivAt (fun x : ℝ => (φ x - φ t) / ((x : ℂ) - t))
      ((deriv φ s * (s - t) - (φ s - φ t) * 1) / (s - t) ^ 2) s :=
    ((h.analytic s hs).differentiableAt.hasDerivAt.sub_const _).div
      ((Complex.ofRealCLM.hasDerivAt (x := s)).sub_const _) h1
  have he : dslope φ t =ᶠ[𝓝 s] fun x : ℝ => (φ x - φ t) / ((x : ℂ) - t) := by
    filter_upwards [dslope_eventuallyEq_slope_of_ne φ hst] with x hx
    rw [hx, slope_def_module, Complex.real_smul]
    push_cast
    ring
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  rw [polePrimitive, dslope_of_ne _ hst.symm, slope_def_module, dslope_same,
    dslope_of_ne _ hst.symm, slope_def_module, dslope_of_ne _ hst, slope_def_module,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- The primitive is analytic. -/
theorem IsCoordinate.analyticOnNhd_polePrimitive (h : IsCoordinate φ K) (hs : s ∈ K) :
    AnalyticOnNhd ℝ (polePrimitive φ s) K :=
  (analyticOnNhd_dslope (analyticOnNhd_dslope h.analytic hs) hs).neg.div
    (analyticOnNhd_dslope h.analytic hs) fun _ ht => h.dslope_ne_zero hs ht

/-- Off the diagonal the derivative of the primitive is the difference of the double poles. -/
theorem IsCoordinate.deriv_polePrimitive (h : IsCoordinate φ K) (hs : s ∈ K) (ht : t ∈ K)
    (hts : t ≠ s) : deriv (polePrimitive φ s) t =
      1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2 := by
  have h1 : (s - t : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hts.symm
  have h2 : φ s - φ t ≠ 0 := sub_ne_zero.2 (h.injOn.ne hs ht hts.symm)
  have hd := (h.analytic t ht).differentiableAt.hasDerivAt
  have he : polePrimitive φ s =ᶠ[𝓝 t]
      fun x : ℝ => 1 / ((s : ℂ) - x) - deriv φ s / (φ s - φ x) := by
    filter_upwards [eventually_ne_nhds hts, hd.continuousAt.eventually_ne (h.injOn.ne ht hs hts)]
      with x hx hx'
    have h3 : (x - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hx
    have h3' : (s - x : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hx.symm
    have h4 : φ x - φ s ≠ 0 := sub_ne_zero.2 hx'
    have h4' : φ s - φ x ≠ 0 := sub_ne_zero.2 hx'.symm
    rw [polePrimitive, dslope_of_ne _ hx, slope_def_module, dslope_same, dslope_of_ne _ hx,
      slope_def_module, Complex.real_smul, Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [he.deriv_eq]
  have h3 := (hasDerivAt_const t (1 : ℂ)).fun_div
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_sub (s : ℂ)) h1
  have h4 := (hasDerivAt_const t (deriv φ s)).fun_div (hd.const_sub (φ s)) h2
  refine (h3.fun_sub h4).deriv.trans ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
  ring

/-- The difference of the double poles is integrable in the second variable. -/
theorem IsCoordinate.integral_doublePole_sub (h : IsCoordinate φ (Icc a b)) (hab : a ≤ b)
    (hs : s ∈ Icc a b) :
    IntervalIntegrable (fun t : ℝ => 1 / ((s : ℂ) - t) ^ 2 -
        deriv φ s * deriv φ t / (φ s - φ t) ^ 2) volume a b ∧
      ∫ t in a..b, (1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2) =
        polePrimitive φ s b - polePrimitive φ s a := by
  have han := h.analyticOnNhd_polePrimitive hs
  have hint : IntervalIntegrable (deriv (polePrimitive φ s)) volume a b :=
    han.deriv.continuousOn.intervalIntegrable_of_Icc hab
  have hae : ∀ᵐ t, t ∈ uIoc a b → deriv (polePrimitive φ s) t =
      1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton s)] with t hts ht
    rw [uIoc_of_le hab] at ht
    exact h.deriv_polePrimitive hs (Ioc_subset_Icc_self ht) hts
  refine ⟨hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    (han t (by rwa [uIcc_of_le hab] at ht)).differentiableAt.hasDerivAt) hint

/-- The double integral of the difference of the double poles, for a branch `l` of the logarithm of
the derivative. -/
theorem IsCoordinate.integral_integral_doublePole_sub (h : IsCoordinate φ (Icc a b)) (hab : a < b)
    {l : ℝ → ℂ} (hl : ContinuousOn l (Icc a b))
    (hl' : ∀ t ∈ Icc a b, Complex.exp (l t) = deriv φ t) :
    IntervalIntegrable (fun s : ℝ => ∫ t in a..b,
        (1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2)) volume a b ∧
      Complex.exp ((∫ s in a..b, ∫ t in a..b,
        (1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2)) / 2) =
          (φ b - φ a) / (b - a) * Complex.exp (-(l a + l b) / 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  obtain ⟨L, hL, hexp, hsymm⟩ := h.exists_log hab.le
  set Q : ℝ → ℝ → ℂ := fun c s => deriv (dslope φ c) s / dslope φ c s with hQ
  have hQc : ∀ c ∈ Icc a b, IntervalIntegrable (Q c) volume a b := fun c hc =>
    ((analyticOnNhd_dslope h.analytic hc).deriv.continuousOn.div
      (analyticOnNhd_dslope h.analytic hc).continuousOn
        fun s hs => h.dslope_ne_zero hc hs).intervalIntegrable_of_Icc hab.le
  have hQi : ∀ c ∈ Icc a b, ∫ s in a..b, Q c s = L (c, b) - L (c, a) := fun c hc =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (f := fun s => L (c, s))
      (by fun_prop) (fun s hs => hasDerivAt_of_exp_eq (by fun_prop)
        (by filter_upwards [Icc_mem_nhds hs.1 hs.2] with x hx using hexp c hc x hx)
        (analyticOnNhd_dslope h.analytic hc s (Ioo_subset_Icc_self hs)).differentiableAt.hasDerivAt)
      (hQc c hc)
  have hae : ∀ᵐ s, s ∈ uIoc a b → Q a s - Q b s =
      ∫ t in a..b, (1 / ((s : ℂ) - t) ^ 2 - deriv φ s * deriv φ t / (φ s - φ t) ^ 2) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with s hsb hs
    rw [uIoc_of_le hab.le] at hs
    have hs' := Ioc_subset_Icc_self hs
    rw [(h.integral_doublePole_sub hab.le hs').2, hQ]
    simp only
    rw [(h.logDeriv_dslope hs' ha hs.1.ne').deriv, (h.logDeriv_dslope hs' hb hsb).deriv,
      mul_div_cancel_right₀ _ (h.dslope_ne_zero ha hs'),
      mul_div_cancel_right₀ _ (h.dslope_ne_zero hb hs')]
    ring
  have hint := (hQc a ha).sub (hQc b hb)
  refine ⟨hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub (hQc a ha) (hQc b hb),
    hQi a ha, hQi b hb]
  have h1 : Complex.exp ((l a - L (a, a)) / 2) * Complex.exp ((l b - L (b, b)) / 2) = 1 := by
    have h2 : EqOn ((fun t => Complex.exp ((l t - L (t, t)) / 2)) ^ 2) 1 (Icc a b) := fun t ht => by
      simp only [Pi.pow_apply, Pi.one_apply]
      rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub,
        hl' t ht, hexp t ht t ht, dslope_same, div_self (h.deriv_ne_zero t ht)]
    rcases isPreconnected_Icc.eq_one_or_eq_neg_one_of_sq_eq (by fun_prop) h2 with h2 | h2 <;>
    exact (congrArg₂ (· * ·) (h2 ha) (h2 hb)).trans (by simp)
  have h2 : dslope φ a b = (φ b - φ a) / (b - a) := by
    rw [dslope_of_ne _ hab.ne', slope_def_module, Complex.real_smul]
    push_cast
    ring
  rw [← h2, ← hexp a ha b hb]
  have h3 := hsymm a ha b hb
  rw [← mul_one (_ * _), ← h1, ← mul_one (Complex.exp _), ← h3]
  simp only [← Complex.exp_add]
  congr 1
  ring

end FurtherTheory
