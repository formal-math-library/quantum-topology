/-
Multiples of a holomorphic function on the strip.
-/
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Multiples of a holomorphic function on the strip

Let `φ` be a holomorphic function on the strip `[0, 1] × ℝ` that decays exponentially at one end
and grows more slowly than `e^{π|t|}` at the other.  The products of `φ` with the functions
`∂h/∂s + i ∂h/∂t`, for `h` smooth with compact support and real on the edges, span a dense subspace
of `L^p` of the strip.

For a test function `g` in the open strip the equation `∂h/∂s + i ∂h/∂t = g` has a solution that is
real on the edges, bounded at the first end and as small as `e^{-π|t|}` at the second: in the
coordinate of the upper half plane it is the sum of the Cauchy transform and its reflection.  Hence
`φ h` decays at both ends, and cutting `h` off shows that `φ g` is in the closure.  These products
are dense, since the zeros of `φ` are isolated.

## Main results

* `SeidelSmith.exists_dbar_eq_strip`: the solution of the Cauchy-Riemann equation.
* `SeidelSmith.eq_zero_of_multiples`: a functional that vanishes on the products is zero.
-/

open Set Metric HeegaardFloer Function MeasureTheory FloerAnalysis Filter
open scoped ContDiff Topology ENNReal ComplexConjugate

noncomputable section

namespace SeidelSmith

/-- A real linear map after multiplication by `a`: its antilinear part is multiplied by `conj a`. -/
theorem dbar_mul (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + Complex.I * L (a * Complex.I) = conj a * (L 1 + Complex.I * L Complex.I) := by
  have h (b : ℂ) : L b = b.re * L 1 + b.im * L Complex.I := by
    conv_lhs => rw [show b = b.re • (1 : ℂ) + b.im • Complex.I by
      simp [Complex.real_smul, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [h a, h (a * Complex.I)]
  have ha : conj a = a.re - a.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [ha, Complex.mul_I_re, Complex.mul_I_im]
  push_cast
  linear_combination a.im * L Complex.I * Complex.I_sq

/-- The holomorphic map of the strip onto the upper half plane that sends the end `σ t → ∞` to
zero. -/
def halfPlaneMap (σ : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (((σ : ℤ) : ℝ) * (q.1 + q.2 * Complex.I) +
    ((1 - ((σ : ℤ) : ℝ)) / 2 : ℝ)))

/-- The inverse of `halfPlaneMap` on the open upper half plane. -/
def halfPlaneInverse (σ : ℤˣ) (w : ℂ) : ℝ × ℝ :=
  (((σ : ℤ) : ℝ) * ((Complex.log w).im / Real.pi - (1 - ((σ : ℤ) : ℝ)) / 2),
    -(((σ : ℤ) : ℝ) * ((Complex.log w).re / Real.pi)))

theorem halfPlaneMap_eq (σ : ℤˣ) (q : ℝ × ℝ) : halfPlaneMap σ q =
    Complex.exp ((-(Real.pi * (σ : ℤ) * q.2) : ℝ) +
      (Real.pi * ((σ : ℤ) * q.1 + (1 - (σ : ℤ)) / 2) : ℝ) * Complex.I) := by
  rw [halfPlaneMap]
  congr 1
  push_cast
  linear_combination (Real.pi * (σ : ℤ) * q.2 : ℂ) * Complex.I_sq

theorem norm_halfPlaneMap (σ : ℤˣ) (q : ℝ × ℝ) :
    ‖halfPlaneMap σ q‖ = Real.exp (-(Real.pi * (σ : ℤ) * q.2)) := by
  rw [halfPlaneMap_eq, Complex.norm_exp]
  simp

theorem im_halfPlaneMap (σ : ℤˣ) (q : ℝ × ℝ) : (halfPlaneMap σ q).im =
    Real.exp (-(Real.pi * (σ : ℤ) * q.2)) * Real.sin (Real.pi * q.1) := by
  rw [halfPlaneMap_eq, Complex.exp_im]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · have : Real.pi * (-q.1 + 1) = Real.pi - Real.pi * q.1 := by ring
    norm_num
    rw [this, Real.sin_pi_sub]

theorem im_halfPlaneMap_pos {σ : ℤˣ} {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    0 < (halfPlaneMap σ q).im := by
  rw [im_halfPlaneMap]
  have h := hq.1
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by have := h.1; positivity)
    (by nlinarith [Real.pi_pos, h.2]))

theorem halfPlaneMap_halfPlaneInverse (σ : ℤˣ) {w : ℂ} (hw : w ≠ 0) :
    halfPlaneMap σ (halfPlaneInverse σ w) = w := by
  rw [halfPlaneMap_eq, halfPlaneInverse]
  conv_rhs => rw [← Complex.exp_log hw, ← Complex.re_add_im (Complex.log w)]
  congr 3
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> · norm_num; field_simp
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> · norm_num; field_simp

theorem halfPlaneInverse_halfPlaneMap (σ : ℤˣ) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    halfPlaneInverse σ (halfPlaneMap σ q) = q := by
  have h := hq.1
  have hpi := Real.pi_pos
  rw [halfPlaneMap_eq, halfPlaneInverse, Complex.log_exp]
  · refine Prod.ext ?_ ?_
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · simp; field_simp
      · simp
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> nlinarith [h.1, h.2]
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> nlinarith [h.1, h.2]

theorem contDiffAt_halfPlaneInverse (σ : ℤˣ) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (halfPlaneInverse σ) w := by
  have h : ContDiffAt ℝ ∞ Complex.log w :=
    (Complex.contDiffAt_log (n := ∞) (Or.inr hw.ne')).restrict_scalars ℝ
  have h₁ : ContDiffAt ℝ ∞ (fun w => (Complex.log w).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w h
  have h₂ : ContDiffAt ℝ ∞ (fun w => (Complex.log w).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w h
  unfold halfPlaneInverse
  fun_prop

theorem exists_hasFDerivAt_halfPlaneMap (σ : ℤˣ) (q : ℝ × ℝ) : ∃ D : ℝ × ℝ →L[ℝ] ℂ,
    HasFDerivAt (halfPlaneMap σ) D q ∧
      D (1, 0) = Real.pi * Complex.I * ((σ : ℤ) : ℝ) * halfPlaneMap σ q ∧
      D (0, 1) = D (1, 0) * Complex.I := by
  let e : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have he (q : ℝ × ℝ) : e q = q.1 + q.2 * Complex.I := Complex.equivRealProdCLM_symm_apply q
  have h := (((e.hasFDerivAt (x := q)).const_mul ((((σ : ℤ) : ℝ) : ℂ))).add_const
    (((1 - ((σ : ℤ) : ℝ)) / 2 : ℝ) : ℂ)).const_mul (Real.pi * Complex.I) |>.cexp
  simp only [he] at h
  refine ⟨_, h, ?_, ?_⟩
  · simp [he, halfPlaneMap]
    ring
  · simp [he]
    ring

theorem contDiff_halfPlaneMap (σ : ℤˣ) : ContDiff ℝ ∞ (halfPlaneMap σ) := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold halfPlaneMap
  fun_prop

/-- The Cauchy-Riemann equation on the strip with a smooth right-hand side that has compact support
in the open strip: there is a smooth solution, real on the edges, that decays like `e^{-π|t|}` at
one end and is bounded at the other. -/
theorem exists_dbar_eq_strip (σ : ℤˣ) {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ openStrip) :
    ∃ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h ∧
      (∀ q ∈ openStrip, fderiv ℝ h q (1, 0) + Complex.I * fderiv ℝ h q (0, 1) = g q) ∧
      (∀ t, (h (0, t)).im = 0 ∧ (h (1, t)).im = 0) ∧
      ∃ C : ℝ, ∀ q, ‖h q‖ * (1 + Real.exp (-(Real.pi * (σ : ℤ) * q.2))) ≤ C := by
  have hW := contDiff_halfPlaneMap σ
  set k : ℂ := Real.pi * Complex.I * ((σ : ℤ) : ℝ) with hk
  have hk0 : k ≠ 0 := by
    have : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
    simp [hk, Real.pi_ne_zero]
  set G : ℂ → ℂ := fun w =>
    if 0 < w.im then (conj (k * w))⁻¹ * g (halfPlaneInverse σ w) else 0 with hG
  have hK : IsCompact (halfPlaneMap σ '' tsupport g) := hc.isCompact.image hW.continuous
  have hsup : support G ⊆ halfPlaneMap σ '' tsupport g := fun w hw => by
    by_cases hi : 0 < w.im
    · have h0 : g (halfPlaneInverse σ w) ≠ 0 := fun h0 => hw (by simp [hG, h0])
      exact ⟨_, subset_tsupport g h0, halfPlaneMap_halfPlaneInverse σ fun h => by simp [h] at hi⟩
    · exact absurd (if_neg hi) hw
  have hts : tsupport G ⊆ {w | 0 < w.im} := (closure_minimal hsup hK.isClosed).trans
    (image_subset_iff.2 fun q hq => im_halfPlaneMap_pos (hs hq))
  have hGs : ContDiff ℝ ∞ G := ContMDiff.contDiff <| contMDiff_of_tsupport fun w hw => by
    have hi : 0 < w.im := hts hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hi
    have h₀ : ContDiffAt ℝ ∞ (fun w => conj (k * w)) w :=
      Complex.conjCLE.contDiff.contDiffAt.comp w (contDiffAt_const.mul contDiffAt_id)
    have h₁ : ContDiffAt ℝ ∞ (fun w => (conj (k * w))⁻¹ * g (halfPlaneInverse σ w)) w :=
      (h₀.inv ((map_ne_zero _).2 (mul_ne_zero hk0 hw0))).mul
        (hg.contDiffAt.comp w (contDiffAt_halfPlaneInverse σ hi))
    refine (h₁.congr_of_eventuallyEq ?_).contMDiffAt
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with v hv
    exact if_pos hv
  obtain ⟨M, hM, heq, hre, C, hC⟩ := exists_dbar_eq_real hGs
    (HasCompactSupport.of_support_subset_isCompact hK hsup) hts
  refine ⟨M ∘ halfPlaneMap σ, hM.comp hW, fun q hq => ?_, fun t => ⟨hre _ ?_, hre _ ?_⟩, C,
    fun q => ?_⟩
  · obtain ⟨D, hD, h₁, h₂⟩ := exists_hasFDerivAt_halfPlaneMap σ q
    have hi := im_halfPlaneMap_pos (σ := σ) hq
    rw [((hM.differentiable (by simp) _).hasFDerivAt.comp q hD).fderiv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₂, dbar_mul, heq _ hi.le,
      hG]
    simp only [if_pos hi, halfPlaneInverse_halfPlaneMap σ hq, h₁, ← hk]
    exact mul_inv_cancel_left₀ ((map_ne_zero _).2 (mul_ne_zero hk0 fun h => by simp [h] at hi)) _
  · simp [im_halfPlaneMap]
  · simp [im_halfPlaneMap]
  · rw [← norm_halfPlaneMap]
    exact hC _

/-- The product of `φ` with a solution of `exists_dbar_eq_strip` decays at both ends. -/
theorem norm_mul_le_of_decay {φ h : ℝ × ℝ → ℂ} {σ : ℤˣ} {δ C C' : ℝ}
    (hdec : ∀ q ∈ strip, 0 ≤ (σ : ℤ) * q.2 → ‖φ q‖ ≤ C * Real.exp (-(δ * |q.2|)))
    (hgr : ∀ q ∈ strip, (σ : ℤ) * q.2 ≤ 0 → ‖φ q‖ ≤ C * Real.exp ((Real.pi - δ) * |q.2|))
    (hh : ∀ q, ‖h q‖ * (1 + Real.exp (-(Real.pi * (σ : ℤ) * q.2))) ≤ C') {q : ℝ × ℝ}
    (hq : q ∈ strip) : ‖φ q * h q‖ ≤ C * C' * Real.exp (-δ * |q.2|) := by
  have h₀ := hh q
  have hexp := Real.exp_pos (-(Real.pi * (σ : ℤ) * q.2))
  rw [norm_mul]
  rcases le_total 0 ((σ : ℤ) * q.2) with ht | ht
  · have h₁ := hdec q hq ht
    calc ‖φ q‖ * ‖h q‖ ≤ C * Real.exp (-(δ * |q.2|)) * C' := by
          refine mul_le_mul h₁ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₁)
          nlinarith [norm_nonneg (h q)]
      _ = _ := by rw [neg_mul]; ring
  · have h₁ := hgr q hq ht
    have ha : |q.2| = -((σ : ℤ) * q.2) := by
      rw [← abs_of_nonpos ht, abs_mul]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have he : Real.exp ((Real.pi - δ) * |q.2|) =
        Real.exp (-δ * |q.2|) * Real.exp (-(Real.pi * (σ : ℤ) * q.2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_assoc, ← mul_neg, ← ha]
      ring
    calc ‖φ q‖ * ‖h q‖ ≤ C * Real.exp ((Real.pi - δ) * |q.2|) * ‖h q‖ :=
          mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ = C * Real.exp (-δ * |q.2|) * (‖h q‖ * Real.exp (-(Real.pi * (σ : ℤ) * q.2))) := by
          rw [he]; ring
      _ ≤ C * Real.exp (-δ * |q.2|) * C' := by
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · nlinarith [norm_nonneg (h q)]
          · have := (norm_nonneg _).trans h₁
            have hC : 0 ≤ C := nonneg_of_mul_nonneg_left this (Real.exp_pos _)
            positivity
      _ = _ := by ring

/-- A functional that vanishes on the products of `φ` with the Cauchy-Riemann derivatives of the
test functions that are real on the edges vanishes on the products of `φ` with the test functions
in the open strip. -/
theorem apply_mul_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {φ : ℝ × ℝ → ℂ}
    (hφ : ContinuousOn φ strip) {σ : ℤˣ} {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ q ∈ strip, 0 ≤ (σ : ℤ) * q.2 → ‖φ q‖ ≤ C * Real.exp (-(δ * |q.2|)))
    (hgr : ∀ q ∈ strip, (σ : ℤ) * q.2 ≤ 0 → ‖φ q‖ ≤ C * Real.exp ((Real.pi - δ) * |q.2|))
    {l : Lp ℂ p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∀ t, (h (0, t)).im = 0 ∧ (h (1, t)).im = 0) →
      ∀ hm : MemLp (fun q => φ q * (fderiv ℝ h q (1, 0) + Complex.I * fderiv ℝ h q (0, 1))) p
        (volume.restrict strip), l (hm.toLp _) = 0)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ openStrip)
    (hm : MemLp (fun q => φ q * g q) p (volume.restrict strip)) : l (hm.toLp _) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨h, hh, heq, hre, C', hC'⟩ := exists_dbar_eq_strip σ hg hc hs
  have hmul := fun q (hq : q ∈ strip) => norm_mul_le_of_decay hdec hgr hC' hq
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ :=
    ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  obtain ⟨N, hN⟩ := hc.isCompact.isBounded.exists_norm_le
  have hE := TR.memLp_exp_decay hp0 hp' 1 hδ
  have hkey (n : ℕ) (hn : N ≤ n) :
      ‖l (hm.toLp _)‖ ≤ ‖l‖ * (2 * M * (C * C') * ((n : ℝ) + 1)⁻¹ * ‖hE.toLp _‖) := by
    set r : ℝ := ((n : ℝ) + 1)⁻¹
    have hr0 : 0 < r := by positivity
    set c : ℝ × ℝ → ℝ := fun q => χ (r • q)
    have hcd : ContDiff ℝ ∞ c := (χ.contDiff (n := ⊤)).comp (contDiff_id.const_smul _)
    have hcs : HasCompactSupport c := χ.hasCompactSupport.comp_smul hr0.ne'
    have hcd' (q v : ℝ × ℝ) : fderiv ℝ c q v = r * fderiv ℝ χ (r • q) v := by
      have h : HasFDerivAt c ((fderiv ℝ χ (r • q)).comp (r • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
        ((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp q
          ((hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul r)
      rw [h.fderiv]
      simp
    have hcg (q : ℝ × ℝ) : c q • g q = g q := by
      by_cases h0 : g q = 0
      · simp [h0]
      · have h1 : c q = 1 := by
          refine χ.one_of_mem_closedBall ?_
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
          show ((n : ℝ) + 1)⁻¹ * ‖q‖ ≤ 1
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith [hN q (subset_tsupport g h0)]
        rw [h1, one_smul]
    set T : ℝ × ℝ → ℂ := fun q =>
      (fderiv ℝ c q (1, 0) + Complex.I * fderiv ℝ c q (0, 1)) * (φ q * h q) with hT
    have hform : ∀ q ∈ openStrip, φ q * (fderiv ℝ (fun q => c q • h q) q (1, 0) +
        Complex.I * fderiv ℝ (fun q => c q • h q) q (0, 1)) = φ q * g q + T q := fun q hq => by
      rw [fderiv_fun_smul (hcd.differentiable (by simp) q) (hh.differentiable (by simp) q)]
      have h₁ := hcg q
      rw [← heq q hq] at h₁ ⊢
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul,
        hT] at h₁ ⊢
      linear_combination φ q * h₁
    have hbound (q v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖(fderiv ℝ c q v : ℂ)‖ ≤ M * r := by
      rw [Complex.norm_real, hcd', norm_mul, Real.norm_of_nonneg hr0.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hr0.le
      exact ((fderiv ℝ χ _).le_of_opNorm_le (hM _) v).trans
        (mul_le_of_le_one_right ((norm_nonneg _).trans (hM 0)) hv)
    have hTb : ∀ᵐ q ∂volume.restrict strip,
        ‖T q‖ ≤ 2 * M * (C * C') * r * ‖1 * Real.exp (-δ * |q.2|)‖ := by
      filter_upwards [ae_restrict_mem CR.measurableSet_strip] with q hq
      have h₁ : ‖(fderiv ℝ c q (1, 0) : ℂ) + Complex.I * fderiv ℝ c q (0, 1)‖ ≤ 2 * (M * r) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, two_mul]
        exact add_le_add (hbound q _ (by simp)) (hbound q _ (by simp))
      rw [hT, norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul h₁ (hmul q hq) (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans
        (le_of_eq ?_)
      ring
    have hTm : MemLp T p (volume.restrict strip) := by
      refine MemLp.of_le_mul hE ?_ hTb
      refine Continuous.aestronglyMeasurable ?_ |>.mul
        ((hφ.aestronglyMeasurable CR.measurableSet_strip).mul hh.continuous.aestronglyMeasurable)
      have := hcd.continuous_fderiv (by simp)
      fun_prop
    have hae : (fun q => φ q * g q + T q) =ᵐ[volume.restrict strip] fun q =>
        φ q * (fderiv ℝ (fun q => c q • h q) q (1, 0) +
          Complex.I * fderiv ℝ (fun q => c q • h q) q (0, 1)) := by
      filter_upwards [TR.ae_mem_openStrip] with q hq using (hform q hq).symm
    have h0 := hl (fun q => c q • h q) (hcd.smul hh) hcs.smul_right
      (fun t => by simp [hre t]) ((hm.add hTm).ae_eq hae)
    have h1 : ((hm.add hTm).ae_eq hae).toLp _ = hm.toLp _ + hTm.toLp _ := by
      rw [← MemLp.toLp_add hm hTm]
      exact (MemLp.toLp_congr _ _ hae).symm
    rw [h1, map_add, add_eq_zero_iff_eq_neg] at h0
    rw [h0, norm_neg]
    refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hTb, hTm.coeFn_toLp, hE.coeFn_toLp] with q h₁ h₂ h₃
    rw [h₂, h₃]
    exact h₁
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := atTop) (f := fun n : ℕ =>
    ‖l‖ * (2 * M * (C * C') * ((n : ℝ) + 1)⁻¹ * ‖hE.toLp _‖)) ?_ ?_)
  · have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * M * (C * C'))).mul_const ‖hE.toLp _‖ |>.const_mul ‖l‖
    simpa using this
  · obtain ⟨n₀, hn₀⟩ := exists_nat_ge N
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact hkey n (hn₀.trans (by exact_mod_cast hn))

/-- A function that is holomorphic on the strip and does not vanish identically vanishes almost
nowhere. -/
theorem ae_ne_zero_of_holomorphic {φ : ℝ × ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ strip)
    (hol : ∀ q ∈ openStrip, fderiv ℝ φ q (1, 0) + Complex.I * fderiv ℝ φ q (0, 1) = 0)
    (hne : ∃ q ∈ openStrip, φ q ≠ 0) : ∀ᵐ q ∂volume.restrict strip, φ q ≠ 0 := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  have hS : IsOpen (e ⁻¹' openStrip) := isOpen_openStrip.preimage e.continuous
  have hpre : IsPreconnected (e ⁻¹' openStrip) :=
    (((convex_Ioo (0 : ℝ) 1).prod convex_univ).linear_preimage
      e.toLinearEquiv.toLinearMap).isPreconnected
  have hd : DifferentiableOn ℂ (φ ∘ e) (e ⁻¹' openStrip) := fun z hz => by
    have h₁ : HasFDerivAt φ (fderiv ℝ φ (e z)) (e z) :=
      ((hφ.contDiffAt (mem_of_superset (isOpen_openStrip.mem_nhds hz)
        TR.openStrip_subset_strip)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.comp z e.hasFDerivAt
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨h₂.differentiableAt, ?_⟩).differentiableWithinAt
    rw [h₂.fderiv]
    have h₃ := hol _ hz
    have h₄ : e 1 = (1, 0) := by simp [he]
    have h₅ : e Complex.I = (0, 1) := by simp [he]
    simp only [ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, h₄, h₅]
    linear_combination -Complex.I * h₃ + fderiv ℝ φ (e z) (0, 1) * Complex.I_sq
  obtain ⟨q₀, hq₀, hne⟩ := hne
  have h := ((hd.analyticOnNhd hS).eqOn_zero_or_eventually_ne_zero_of_preconnected
    hpre).resolve_left fun h => hne (by simpa using h (show e.symm q₀ ∈ e ⁻¹' openStrip by simpa))
  have h' := (ae_restrict_iff' hS.measurableSet).1
    (h.filter_mono (ae_restrict_le_codiscreteWithin (μ := volume) hS.measurableSet))
  have hm := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae h'
  rw [← restrict_openStrip, ae_restrict_iff' isOpen_openStrip.measurableSet]
  filter_upwards [hm] with q hq hq' using hq hq'

/-- **Multiples of a holomorphic function.**  Let `φ` be holomorphic on the strip, decay at one end
and grow more slowly than `e^{π|t|}` at the other.  A functional on `L^p` that vanishes on the
products of `φ` with the Cauchy-Riemann derivatives of the test functions that are real on the
edges is zero. -/
theorem eq_zero_of_multiples {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ strip)
    (hol : ∀ q ∈ openStrip, fderiv ℝ φ q (1, 0) + Complex.I * fderiv ℝ φ q (0, 1) = 0)
    (hne : ∃ q ∈ openStrip, φ q ≠ 0) {σ : ℤˣ} {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ q ∈ strip, 0 ≤ (σ : ℤ) * q.2 → ‖φ q‖ ≤ C * Real.exp (-(δ * |q.2|)))
    (hgr : ∀ q ∈ strip, (σ : ℤ) * q.2 ≤ 0 → ‖φ q‖ ≤ C * Real.exp ((Real.pi - δ) * |q.2|))
    {l : Lp ℂ p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∀ t, (h (0, t)).im = 0 ∧ (h (1, t)).im = 0) →
      ∀ hm : MemLp (fun q => φ q * (fderiv ℝ h q (1, 0) + Complex.I * fderiv ℝ h q (0, 1))) p
        (volume.restrict strip), l (hm.toLp _) = 0) : l = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hne' := ae_ne_zero_of_holomorphic hφ hol hne
  have hφat (q : ℝ × ℝ) (hq : q ∈ openStrip) : ContDiffAt ℝ ∞ φ q :=
    hφ.contDiffAt (mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip)
  have hU : IsOpen (openStrip ∩ φ ⁻¹' {0}ᶜ) :=
    (hφ.continuousOn.mono TR.openStrip_subset_strip).isOpen_inter_preimage isOpen_openStrip
      isOpen_compl_singleton
  obtain ⟨w, hwU, hw, hwr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have hw0 (q : ℝ × ℝ) : 0 ≤ w q := (hwr (mem_range_self q)).1
  refine DFunLike.coe_injective
    (Continuous.ext_on (Lp.dense_hasCompactSupport_contDiff hp') l.continuous continuous_const ?_)
  rintro f ⟨g, hfg, hgc, hg⟩
  set ψ : ℕ → ℝ × ℝ → ℝ := fun n q => Real.smoothTransition (n * w q - 1) with hψ
  have hψs (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hw).sub contDiff_const)
  set a : ℕ → ℝ × ℝ → ℂ := fun n q => ψ n q • ((φ q)⁻¹ * g q) with ha
  have hsup (n : ℕ) : tsupport (a n) ⊆ (openStrip ∩ φ ⁻¹' {0}ᶜ) ∩ tsupport g := by
    have h₁ : support (a n) ⊆ {q | 1 ≤ n * w q} ∩ tsupport g := fun q hq => by
      refine ⟨?_, subset_tsupport g fun h => hq (by simp [ha, h])⟩
      by_contra h
      exact hq (by
        simp [ha, hψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_le.1 h).le)])
    have h₂ : IsClosed ({q | 1 ≤ n * w q} ∩ tsupport g) :=
      (isClosed_le continuous_const (continuous_const.mul hw.continuous)).inter
        (isClosed_tsupport g)
    refine (closure_minimal h₁ h₂).trans (inter_subset_inter_left _ fun q hq => ?_)
    rw [← hwU]
    intro h
    have : (1 : ℝ) ≤ n * w q := hq
    rw [h, mul_zero] at this
    linarith
  have has (n : ℕ) : ContDiff ℝ ∞ (a n) := ContMDiff.contDiff <| contMDiff_of_tsupport fun q hq =>
    have hq' := (hsup n hq).1
    ((hψs n).contDiffAt.smul (((hφat q hq'.1).inv hq'.2).mul hg.contDiffAt)).contMDiffAt
  have hac (n : ℕ) : HasCompactSupport (a n) :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact
      ((subset_tsupport _).trans ((hsup n).trans inter_subset_right))
  have hae (n : ℕ) : (fun q => ψ n q • g q) =ᵐ[volume.restrict strip] fun q => φ q * a n q := by
    filter_upwards [hne'] with q hq
    simp only [ha, Complex.real_smul]
    field_simp
  have hm (n : ℕ) : MemLp (fun q => φ q * a n q) p (volume.restrict strip) :=
    (((hψs n).continuous.smul hg.continuous).memLp_of_hasCompactSupport hgc.smul_left).ae_eq (hae n)
  have h0 (n : ℕ) : l ((hm n).toLp _) = 0 := apply_mul_eq_zero hp' hφ.continuousOn hδ hdec hgr hl
    (has n) (hac n) ((hsup n).trans fun q hq => hq.1.1) (hm n)
  have hlim : Tendsto (fun n => (hm n).toLp _) atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have := LP.tendsto_eLpNorm_zero_of_dominated (μ := volume.restrict strip) hp0 hp' (g := g)
      (f := fun n q => (ψ n q - 1) • g q)
      (fun n => (((hψs n).continuous.sub continuous_const).smul hg.continuous).aestronglyMeasurable)
      (hg.continuous.memLp_of_hasCompactSupport hgc) (fun n => Eventually.of_forall fun q => ?_) ?_
    · refine this.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [hfg, hae n, (hm n).coeFn_toLp] with q h₁ h₂ h₃
      rw [Pi.sub_apply, h₁, h₃, ← h₂, sub_smul, one_smul]
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [Real.smoothTransition.nonneg (n * w q - 1)]
      · linarith [Real.smoothTransition.le_one (n * w q - 1)]
    · filter_upwards [hne', TR.ae_mem_openStrip] with q hq hq'
      have hwq : 0 < w q := (hw0 q).lt_of_ne' (by
        have : q ∈ support w := hwU ▸ ⟨hq', hq⟩
        exact this)
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 / w q)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have h₁ : 2 / w q ≤ n := hn₀.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hwq] at h₁
      simp [hψ, Real.smoothTransition.one_of_one_le (show 1 ≤ n * w q - 1 by linarith)]
  have h := (l.continuous.tendsto f).comp hlim
  simp only [Function.comp_def, h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end SeidelSmith
