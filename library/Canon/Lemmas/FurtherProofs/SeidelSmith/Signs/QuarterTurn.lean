/-
Solutions on the strip with the zero order terms of a quarter turn.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TR.WeakCarleman
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Solutions with the zero order terms of a quarter turn

Let `ξ` be a decaying solution of `∂ξ/∂s + i ∂ξ/∂t + B ξ = 0` on the strip `[0, 1] × ℝ`, real on
both edges, where `∑ wᵢ (B w)ᵢ = -(π/2) i ∑ wᵢ²` for all `w`.  Then `ξ = 0`.

The function `e^{-iπs} ∑ ξᵢ²` is holomorphic, not negative on one edge and not positive on the
other, so that the Cauchy integral theorem makes it zero on both.  A solution that is zero on the
edges is of class `C¹` on the plane when it is continued by zero, and the Carleman estimate shows
that it vanishes.

## Main results

* `SeidelSmith.eq_zero_of_edges`: a solution that is zero on both edges is zero.
* `SeidelSmith.eq_zero_of_quarterTurn`: the theorem.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation MeasureTheory Function
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {B : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {ξ : ℝ × ℝ → Fin n → ℂ}

/-- The function `e^{-iπs} ∑ ξᵢ²` of `s + it`. -/
def turnedSquare (ξ : ℝ × ℝ → Fin n → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * Real.pi * z.re)) * ∑ i, ξ (z.re, z.im) i ^ 2

theorem differentiableAt_turnedSquare
    (hB : ∀ p ∈ strip, ∀ w : Fin n → ℂ,
      ∑ i, w i * B p w i = -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2)
    (hξ : ContDiffOn ℝ ∞ ξ strip) (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℂ (turnedSquare ξ) z := by
  set p : ℝ × ℝ := (z.re, z.im) with hp
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
  have hn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show p ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨hz, mem_univ _⟩)) (prod_mono_left Ioo_subset_Icc_self)
  set D := fderivWithin ℝ ξ strip p with hD
  have hDp : HasFDerivAt ξ D p :=
    ((hξ.differentiableOn (by simp)) p hps).hasFDerivWithinAt.hasFDerivAt hn
  have h₁ (i : Fin n) : HasFDerivAt (fun z : ℂ => ξ (z.re, z.im) i)
      ((ContinuousLinearMap.proj i).comp (D.comp Complex.equivRealProdCLM.toContinuousLinearMap))
        z :=
    (hasFDerivAt_pi'.1 (hDp.comp z Complex.equivRealProdCLM.hasFDerivAt)) i
  have h₂ := (((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt (x := z)).const_mul
    (Complex.I * Real.pi)).neg.cexp.mul (HasFDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (h₁ i).pow 2)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h₂.differentiableAt, ?_⟩
  have h₃ (i : Fin n) : D (1, 0) i + Complex.I * D (0, 1) i + B p (ξ p) i = 0 := by
    have h := congrFun (congrFun h0 p) i
    rwa [fieldOperator_apply _ _ _ hps] at h
  have h₄ := hB p hps (ξ p)
  have h₅ : fderiv ℝ (turnedSquare ξ) z = _ := h₂.fderiv
  rw [h₅]
  have h₆ : ∑ i, ξ p i * D (1, 0) i + Complex.I * ∑ i, ξ p i * D (0, 1) i +
      ∑ i, ξ p i * B p (ξ p) i = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination ξ p i * h₃ i
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Complex.equivRealProdCLM_apply, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.reCLM_apply, Complex.ofRealCLM_apply]
  have h₇ (a : Fin n → ℂ) : ∑ i, 2 • ξ (z.re, z.im) i ^ (2 - 1) * a i = 2 * ∑ i, ξ p i * a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hp, mul_assoc]
  rw [h₇, h₇]
  generalize Complex.exp ((-fun y => Complex.I * ↑Real.pi * ↑y.re) z) = E
  push_cast
  linear_combination -2 * Complex.I * E * h₆ + 2 * Complex.I * E * h₄ +
    2 * E * (∑ i, ξ p i * D (0, 1) i) * Complex.I_sq

/-- A function that is holomorphic on the strip and decays at both ends takes the same values at
both edges, if the differences are not negative. -/
theorem eq_zero_of_edge_difference {g : ℂ → ℂ} (hc : ContinuousOn g (Complex.re ⁻¹' Icc 0 1))
    (hd : DifferentiableOn ℂ g (Complex.re ⁻¹' Ioo 0 1)) {C δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ‖g z‖ ≤ C * Real.exp (-δ * |z.im|)) {h : ℝ → ℝ}
    (hh : Continuous h) (h0 : ∀ y, 0 ≤ h y)
    (he : ∀ y : ℝ, g (y * Complex.I) - g (1 + y * Complex.I) = h y) (y : ℝ) : h y = 0 := by
  have hint (R : ℝ) (hR : 0 ≤ R) : ∫ y in -R..R, h y ≤ 2 * C * Real.exp (-δ * R) := by
    have h₁ : (∫ x in (0 : ℝ)..1, g (x + (-R : ℝ) * Complex.I)) -
        (∫ x in (0 : ℝ)..1, g (x + R * Complex.I)) +
        Complex.I • (∫ y in -R..R, g ((1 : ℝ) + y * Complex.I)) -
        Complex.I • (∫ y in -R..R, g ((0 : ℝ) + y * Complex.I)) = 0 :=
      Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
        ⟨0, -R⟩ ⟨1, R⟩ (hc.mono fun z hz => by simpa using hz.1) (hd.mono fun z hz => by
          simpa using hz.1)
    have hline {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
        IntervalIntegrable (fun y : ℝ => g (a + y * Complex.I)) volume (-R) R :=
      (hc.comp_continuous (by fun_prop) fun y => by simpa using ha).intervalIntegrable _ _
    have h₂ : ((∫ y in -R..R, h y : ℝ) : ℂ) = (∫ y in -R..R, g ((0 : ℝ) + y * Complex.I)) -
        ∫ y in -R..R, g ((1 : ℝ) + y * Complex.I) := by
      rw [← intervalIntegral.integral_sub (hline (by simp)) (hline (by simp)),
        ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun y _ => by simp [he]
    have h₃ {t : ℝ} (ht : |t| = R) :
        ‖∫ x : ℝ in (0 : ℝ)..1, g (x + t * Complex.I)‖ ≤ C * Real.exp (-δ * R) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-δ * R))
        fun x hx => ?_).trans (by simp)
      rw [uIoc_of_le zero_le_one] at hx
      simpa [ht] using hg (x + t * Complex.I) (by simpa using Ioc_subset_Icc_self hx)
    have h₄ : ((∫ y in -R..R, h y : ℝ) : ℂ) =
        -Complex.I * ((∫ x in (0 : ℝ)..1, g (x + (-R : ℝ) * Complex.I)) -
          ∫ x in (0 : ℝ)..1, g (x + R * Complex.I)) := by
      rw [h₂]
      simp only [smul_eq_mul] at h₁
      linear_combination Complex.I * h₁ + ((∫ y in -R..R, g ((0 : ℝ) + y * Complex.I)) -
        ∫ y in -R..R, g ((1 : ℝ) + y * Complex.I)) * Complex.I_sq
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h₄, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    linarith [h₃ (t := -R) (by simp [abs_of_nonneg hR]), h₃ (t := R) (abs_of_nonneg hR)]
  by_contra hy
  have hpos : 0 < ∫ y in -(|y| + 1)..|y| + 1, h y := by
    refine intervalIntegral.integral_pos (by linarith [abs_nonneg y]) hh.continuousOn
      (fun x _ => h0 x) ⟨y, ⟨?_, ?_⟩, (h0 y).lt_of_ne' hy⟩
    · linarith [neg_abs_le y]
    · linarith [le_abs_self y]
  have hlim : Tendsto (fun R : ℝ => 2 * C * Real.exp (-δ * R)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (2 * C)
  refine hpos.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop (|y| + 1)] with R hR
  refine le_trans ?_ (hint R (by linarith [abs_nonneg y]))
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith [abs_nonneg y]) hR
    (Eventually.of_forall h0) (hh.intervalIntegrable _ _)

/-- A decaying solution with real values on the edges is zero there. -/
theorem eq_zero_on_edges
    (hB : ∀ p ∈ strip, ∀ w : Fin n → ℂ,
      ∑ i, w i * B p w i = -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2)
    (hξ : ξ ∈ stripSections n) (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0) (t : ℝ) :
    ξ (0, t) = 0 ∧ ξ (1, t) = 0 := by
  obtain ⟨⟨hout, hs, hdec⟩, hreal⟩ := hξ
  obtain ⟨δ, hδ, C, hC⟩ := hdec 0
  simp only [norm_iteratedFDerivWithin_zero] at hC
  have hpair : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
  have hcont : ContinuousOn (fun z : ℂ => ξ (z.re, z.im)) (Complex.re ⁻¹' Icc 0 1) :=
    hs.continuousOn.comp hpair.continuousOn fun z hz => ⟨hz, mem_univ _⟩
  have hedge {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) : Continuous fun t : ℝ => ξ (s, t) :=
    hs.continuousOn.comp_continuous (by fun_prop) fun t => ⟨hs', mem_univ _⟩
  have hcomp {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) (i : Fin n) :
      Continuous fun t : ℝ => (ξ (s, t) i).re :=
    Complex.continuous_re.comp ((continuous_apply i).comp (hedge hs'))
  have hsq (s t : ℝ) (hr : ξ (s, t) ∈ realVectors n) :
      ∑ i, ξ (s, t) i ^ 2 = ((∑ i, (ξ (s, t) i).re ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.re_add_im (ξ (s, t) i), hr i]
    simp
  have h₁ := eq_zero_of_edge_difference (g := turnedSquare ξ) (C := n * C ^ 2) (δ := 2 * δ)
    (h := fun t => ∑ i, (ξ (0, t) i).re ^ 2 + ∑ i, (ξ (1, t) i).re ^ 2)
    ((by fun_prop : Continuous fun z : ℂ =>
      Complex.exp (-(Complex.I * Real.pi * z.re))).continuousOn.mul
        (continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hcont).pow 2))
    (fun z hz => (differentiableAt_turnedSquare hB hs h0 hz).differentiableWithinAt)
    (by positivity) (fun z hz => ?_)
    ((continuous_finsetSum _ fun i _ => (hcomp (by simp) i).pow 2).add
      (continuous_finsetSum _ fun i _ => (hcomp (by simp) i).pow 2)) (fun y => by positivity)
    (fun y => ?_) t
  · have h₂ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)).1 h₁
    have hzero {s : ℝ} (hr : ξ (s, t) ∈ realVectors n)
        (h : ∑ i, (ξ (s, t) i).re ^ 2 = 0) : ξ (s, t) = 0 := funext fun i =>
      Complex.ext (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => sq_nonneg _).1 h i (Finset.mem_univ i))) (hr i)
    exact ⟨hzero (hreal t).1 h₂.1, hzero (hreal t).2 h₂.2⟩
  · rw [turnedSquare, norm_mul, show -(Complex.I * Real.pi * z.re) =
      ((-(Real.pi * z.re) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    have h₂ := hC (z.re, z.im) ⟨hz, mem_univ _⟩
    calc ‖∑ i, ξ (z.re, z.im) i ^ 2‖ ≤ ∑ _i : Fin n, (C * Real.exp (-δ * |z.im|)) ^ 2 := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans h₂) 2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            ← Real.exp_nat_mul]
          push_cast
          ring_nf
  · have h₂ : Complex.exp (-(Complex.I * Real.pi)) = -1 := by
      rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have h₃ : turnedSquare ξ (y * Complex.I) = ∑ i, ξ (0, y) i ^ 2 := by simp [turnedSquare]
    have h₄ : turnedSquare ξ (1 + y * Complex.I) = -∑ i, ξ (1, y) i ^ 2 := by
      simp [turnedSquare, h₂]
    rw [h₃, h₄, hsq 0 y (hreal y).1, hsq 1 y (hreal y).2]
    push_cast
    ring

/-- A solution that is zero on both edges has the differential zero there. -/
theorem eq_zero_of_mem_edge (hξ : ContDiffOn ℝ ∞ ξ strip)
    (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0)
    (hedge : ∀ t, ξ (0, t) = 0 ∧ ξ (1, t) = 0) {p : ℝ × ℝ} (hp : p ∈ strip) (hpn : strip ∉ 𝓝 p) :
    ξ p = 0 ∧ fderivWithin ℝ ξ strip p = 0 := by
  obtain ⟨s, t⟩ := p
  have hs : s = 0 ∨ s = 1 := by
    by_contra! h
    exact hpn (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (s, t) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨⟨hp.1.1.lt_of_ne' h.1, hp.1.2.lt_of_ne h.2⟩,
        mem_univ _⟩)) (prod_mono_left Ioo_subset_Icc_self))
  have hline (τ : ℝ) : ξ (s, τ) = 0 := by
    rcases hs with rfl | rfl
    exacts [(hedge τ).1, (hedge τ).2]
  have h₁ := ((hξ.differentiableOn (by simp)) _ hp).hasFDerivWithinAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    (Eventually.of_forall fun τ => ⟨hp.1, mem_univ _⟩)
  have h₂ : fderivWithin ℝ ξ strip (s, t) (0, 1) = 0 :=
    h₁.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall hline))
  have h₃ := congrFun h0 (s, t)
  rw [fieldOperator_apply _ _ _ hp, h₂, hline, map_zero, map_zero, add_zero, add_zero] at h₃
  refine ⟨hline t, ContinuousLinearMap.ext fun v => ?_⟩
  rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by simp, map_add, map_smul, map_smul, h₂, h₃]
  simp

/-- A solution that is zero on both edges is of class `C¹` on the plane. -/
theorem contDiff_of_edges (hξ : ξ ∈ stripTargets n)
    (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0)
    (hedge : ∀ t, ξ (0, t) = 0 ∧ ξ (1, t) = 0) :
    ContDiff ℝ 1 ξ ∧ ∀ p, fderiv ℝ ξ p = strip.indicator (fderivWithin ℝ ξ strip) p := by
  have hcl : IsClosed strip := isClosed_Icc.prod isClosed_univ
  have h₁ (p : ℝ × ℝ) : HasFDerivAt ξ (strip.indicator (fderivWithin ℝ ξ strip) p) p := by
    by_cases hp : p ∈ strip
    · have hD := ((hξ.2.1.differentiableOn (by simp)) _ hp).hasFDerivWithinAt
      rw [indicator_of_mem hp]
      by_cases hpn : strip ∈ 𝓝 p
      · exact hD.hasFDerivAt hpn
      · obtain ⟨h₁, h₂⟩ := eq_zero_of_mem_edge hξ.2.1 h0 hedge hp hpn
        rw [h₂] at hD ⊢
        have h₃ := hD.union ((hasFDerivWithinAt_const 0 p stripᶜ).congr (fun q hq => hξ.1 q hq) h₁)
        rwa [union_compl_self, hasFDerivWithinAt_univ] at h₃
    · rw [indicator_of_notMem hp]
      exact (hasFDerivAt_const 0 p).congr_of_eventuallyEq
        (mem_of_superset (hcl.isOpen_compl.mem_nhds hp) fun q hq => hξ.1 q hq)
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_indicator (fun p hp => ?_) ?_, h₁⟩,
    fun p => (h₁ p).fderiv⟩
  · exact (eq_zero_of_mem_edge hξ.2.1 h0 hedge (hcl.frontier_subset hp) fun h =>
      hp.2 (mem_interior_iff_mem_nhds.2 h)).2
  · rw [hcl.closure_eq]
    exact hξ.2.1.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)

/-- The Cauchy-Riemann derivative of a map of class `C¹` with compact support, as a weak one. -/
theorem integral_smul_dbar {v : ℂ → ℂ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x, φ x • (fderiv ℝ v x 1 + Complex.I * fderiv ℝ v x Complex.I) =
      -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x := by
  have hi₁ (w : ℂ) : Integrable fun x => φ x • fderiv ℝ v x w :=
    (hφ.continuous.smul ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w).smul_left
  have hi₂ (w : ℂ) : Integrable fun x => fderiv ℝ φ x w • v x :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      hv.continuous).integrable_of_hasCompactSupport hc.smul_left
  have key (w : ℂ) : ∫ x, φ x • fderiv ℝ v x w = -∫ x, fderiv ℝ φ x w • v x :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (hi₂ w) (hi₁ w)
      ((hφ.continuous.smul hv.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (fun x _ => hφ.differentiable one_ne_zero x) fun x _ => hv.differentiable one_ne_zero x
  have h₁ : (fun x => φ x • (fderiv ℝ v x 1 + Complex.I * fderiv ℝ v x Complex.I)) =
      fun x => φ x • fderiv ℝ v x 1 + Complex.I * (φ x • fderiv ℝ v x Complex.I) := by
    funext x
    rw [smul_add, mul_smul_comm]
  have h₂ : (fun x => ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x) =
      fun x => fderiv ℝ φ x 1 • v x + Complex.I * (fderiv ℝ φ x Complex.I • v x) := by
    funext x
    simp only [Complex.real_smul]
    ring
  rw [h₁, h₂, integral_add (hi₁ 1) ((hi₁ _).const_mul _), integral_const_mul, key, key,
    integral_add (hi₂ 1) ((hi₂ _).const_mul _), integral_const_mul]
  ring

/-- A solution that is zero on both edges is zero. -/
theorem eq_zero_of_edges (hB : ContinuousOn B strip) (hξ : ξ ∈ stripTargets n)
    (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0)
    (hedge : ∀ t, ξ (0, t) = 0 ∧ ξ (1, t) = 0) : ξ = 0 := by
  obtain ⟨h₁, h₂⟩ := contDiff_of_edges hξ h0 hedge
  set e : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hcl : IsClosed strip := isClosed_Icc.prod isClosed_univ
  refine funext fun p => ?_
  set z₁ : ℂ := p.1 + p.2 * Complex.I with hz₁
  set b : ℝ := dist z₁ (-1) + 1 with hb
  have hb0 : 0 < b := by positivity
  set χ : ContDiffBump (-1 : ℂ) := ⟨b, b + 1, hb0, by linarith⟩ with hχ
  set v : Fin n → ℂ → ℂ := fun i z => χ z • ξ (e z) i with hv
  have hξe (i : Fin n) : ContDiff ℝ 1 fun z => ξ (e z) i :=
    (contDiff_pi.1 h₁ i).comp e.contDiff
  have hvs (i : Fin n) : ContDiff ℝ 1 (v i) := χ.contDiff.smul (hξe i)
  have hvc (i : Fin n) : HasCompactSupport (v i) := χ.hasCompactSupport.smul_right
  have hsup (i : Fin n) : tsupport (v i) ⊆ closedBall 0 (b + 2) :=
    (tsupport_smul_subset_left _ _).trans (χ.tsupport_eq.trans_subset
      (closedBall_subset_closedBall' (by simp [hχ]; linarith)))
  have hgs (i : Fin n) : Continuous fun z =>
      fderiv ℝ (v i) z 1 + Complex.I * fderiv ℝ (v i) z Complex.I := by
    have := (hvs i).continuous_fderiv one_ne_zero
    fun_prop
  obtain ⟨M, hM⟩ := (((isCompact_closedBall (-1 : ℂ) b).image e.continuous).inter_right
    hcl).exists_bound_of_continuousOn (hB.mono inter_subset_right)
  have h₃ := eqOn_zero_of_weak_dbar_le (fun i => (hvs i).continuous) hgs
    (fun i => (subset_tsupport _).trans (hsup i)) (fun i => ?_)
    (fun i φ hφ _ => integral_smul_dbar (hvs i) (hvc i) (hφ.of_le (by simp))) (a := -1) (r₀ := 1)
    (b := b) (M := M) one_pos ?_ ?_
  · have hz : z₁ ∈ ball (-1 : ℂ) b := by rw [mem_ball]; linarith
    have hp : e z₁ = p := by
      ext <;> simp [e, hz₁]
    refine funext fun i => ?_
    have h : χ z₁ • ξ (e z₁) i = 0 := h₃ i hz
    rwa [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul, hp] at h
  · intro z hz
    by_contra h
    have h' : z ∉ tsupport (v i) := fun h' => h (hsup i h')
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ h'])
  · intro z hz i
    have h₄ : v i =ᶠ[𝓝 z] fun z => ξ (e z) i := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with y hy
      simp [hv, hy]
    have h₅ : HasFDerivAt (fun z => ξ (e z) i)
        ((ContinuousLinearMap.proj i).comp ((fderiv ℝ ξ (e z)).comp e)) z :=
      (hasFDerivAt_pi'.1 (((h₁.differentiable one_ne_zero) (e z)).hasFDerivAt.comp z
        e.hasFDerivAt)) i
    have h₆ : ∑ j, ‖v j z‖ = ∑ j, ‖ξ (e z) j‖ := by
      simp [hv, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have h₇ : e 1 = (1, 0) ∧ e Complex.I = (0, 1) := by simp [e]
    rw [h₄.fderiv_eq, h₅.fderiv, h₂, h₆]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h₇]
    by_cases hs : e z ∈ strip
    · have h : fderivWithin ℝ ξ strip (e z) (1, 0) i + Complex.I *
          fderivWithin ℝ ξ strip (e z) (0, 1) i + B (e z) (ξ (e z)) i = 0 := by
        have h := congrFun (congrFun h0 (e z)) i
        rwa [fieldOperator_apply _ _ _ hs] at h
      rw [indicator_of_mem hs, eq_neg_of_add_eq_zero_left h, norm_neg]
      have h₈ : ‖ξ (e z)‖ ≤ ∑ j, ‖ξ (e z) j‖ :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 fun j =>
          Finset.single_le_sum (f := fun j => ‖ξ (e z) j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_univ j)
      have h₉ := hM _ ⟨mem_image_of_mem e (ball_subset_closedBall hz), hs⟩
      exact (norm_le_pi_norm _ i).trans (((B (e z)).le_of_opNorm_le h₉ _).trans
        (mul_le_mul_of_nonneg_left h₈ ((norm_nonneg _).trans h₉)))
    · simp [indicator_of_notMem hs, hξ.1 _ hs]
  · intro i z hz
    have h : e z ∉ strip := fun h => by
      have h' : 0 ≤ z.re := h.1.1
      have h'' := (Complex.abs_re_le_norm (z - -1)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re] at h''
      linarith [le_abs_self (z.re - -1)]
    simp [hv, hξ.1 _ h]

/-- A decaying solution with real values on the edges is zero, if the zero order terms are those of
a quarter turn up to terms that are orthogonal for the sum of squares. -/
theorem eq_zero_of_quarterTurn {B : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hBs : ContDiffOn ℝ ∞ B strip) (hB : ∀ p ∈ strip, ∀ w : Fin n → ℂ,
      ∑ i, w i * B p w i = -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2)
    {ξ : ℝ × ℝ → Fin n → ℂ} (hξ : ξ ∈ stripSections n)
    (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0) : ξ = 0 :=
  eq_zero_of_edges hBs.continuousOn hξ.1 h0 (eq_zero_on_edges hB hξ h0)

end SeidelSmith
