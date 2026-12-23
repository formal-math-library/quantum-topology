/-
Regularity of the Cauchy transforms on the closed upper half plane.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform

/-!
# The transforms solve the equation

With `k` the identity `halfTransform k g` solves `∂u/∂x + i ∂u/∂y = g` inside the half plane and
with `k` the conjugation it is holomorphic there.  Both are smooth up to the boundary and, in strip
coordinates at infinity, bounded with all derivatives below the rate `1 - β`.

## Main statements

* `KnotContact.contDiffOn_halfTransform`, `KnotContact.halfTransform_equation`.
* `KnotContact.isExpBelow_halfTransform`.
-/

open MeasureTheory Set Metric Filter StableMappingClass.Moduli
open scoped ContDiff Topology Real
open Complex (I)

noncomputable section

namespace KnotContact

variable {β : ℝ} {g : ℂ → ℂ}

theorem closure_upperOpen : closure {z : ℂ | 0 < z.im} = upperHalf :=
  Complex.closure_setOfPred_lt_im 0

/-- The transform is at most a multiple of `|z| ^ (1 - p)` for some `p` above `β`. -/
theorem exists_norm_halfTransform_le (k : ℂ ≃ₗᵢ[ℝ] ℂ) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) :
    ∃ p C : ℝ, β < p ∧ ∀ z : ℂ, z ≠ 0 → ‖halfTransform k g z‖ ≤ C * ‖z‖ ^ (1 - p) := by
  obtain ⟨p, C, hp, hp2, hC0, hC⟩ := h.exists_le hβ2
  obtain ⟨K, hK⟩ := exists_weight_bound (hβ.trans_lt hp) hp2
  refine ⟨p, ‖(2 * π : ℂ)⁻¹‖ * (C * K), hp, fun z hz => ?_⟩
  rw [halfTransform, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (integrableOn_kernel k (hβ.trans_lt hp) z h.1.continuousOn hC).2.trans
    (mul_le_mul_of_nonneg_left (hK z hz) hC0)

/-- A function that is differentiable in the complex sense solves the homogeneous equation. -/
theorem fderiv_add_I_mul_fderiv_eq_zero {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 := by
  rw [h.fderiv_restrictScalars ℝ]
  show fderiv ℂ f z 1 + I * fderiv ℂ f z I = 0
  rw [show fderiv ℂ f z I = I * fderiv ℂ f z 1 by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]]
  linear_combination (fderiv ℂ f z 1) * Complex.I_mul_I

/-- With the points conjugated the transform is holomorphic inside. -/
theorem differentiableAt_halfTransform_conj (hβ : 1 ≤ β) (hβ2 : β < 2) (h : IsSymbol β g) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (halfTransform Complex.conjLIE g) z := by
  obtain ⟨p, C, hp, -, -, hC⟩ := h.exists_le hβ2
  refine differentiableAt_halfTransform _ (hβ.trans_lt hp) h.1.continuousOn hC hz
    fun x (hx : 0 ≤ x.im) e => absurd e (not_lt.2 ?_)
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  simp
  linarith

/-- Inside the half plane the transform is differentiable and solves `∂u/∂x + i ∂u/∂y = g`. -/
theorem halfTransform_refl_equation (hβ : 1 ≤ β) (hβ2 : β < 2) (h : IsSymbol β g) {z₀ : ℂ}
    (hz : 0 < z₀.im) :
    DifferentiableAt ℝ (halfTransform (LinearIsometryEquiv.refl ℝ ℂ) g) z₀ ∧
      fderiv ℝ (halfTransform (LinearIsometryEquiv.refl ℝ ℂ) g) z₀ 1 +
        I * fderiv ℝ (halfTransform (LinearIsometryEquiv.refl ℝ ℂ) g) z₀ I = g z₀ := by
  classical
  set k := LinearIsometryEquiv.refl ℝ ℂ
  obtain ⟨p, C, hp, -, hC0, hC⟩ := h.exists_le hβ2
  have hp1 : 1 < p := hβ.trans_lt hp
  let χ : ContDiffBump z₀ := ⟨z₀.im / 4, z₀.im / 2, by linarith, by linarith⟩
  set σ : ℂ → ℂ := fun x => χ x • g x with hσdef
  have hsub : tsupport σ ⊆ {x : ℂ | 0 < x.im} := by
    refine (tsupport_smul_subset_left _ _).trans ?_
    rw [χ.tsupport_eq]
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (z₀ - x))
    simp only [mem_ofPred_eq, Complex.sub_im] at this ⊢
    rw [norm_sub_rev] at this
    linarith [show ‖x - z₀‖ ≤ z₀.im / 2 from hx]
  have hσ : ContDiff ℝ ∞ σ := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases lt_or_ge 0 x.im with hx | hx
    · exact χ.contDiffAt.smul (h.1.contDiffAt (upperHalf_mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun e => (not_lt.2 hx) (hsub e)
  have hσc : HasCompactSupport σ := χ.hasCompactSupport.smul_right
  obtain ⟨u, hu, hbar, hu'⟩ := exists_wirtingerBar_eq hσ hσc
  set τ : ℂ → ℂ := fun x => g x - σ x with hτ
  have hb : ∀ x ∈ upperHalf, ‖σ x‖ ≤ C * (1 + ‖x‖) ^ (-p) ∧ ‖τ x‖ ≤ C * (1 + ‖x‖) ^ (-p) := by
    intro x hx
    constructor
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hC x hx)
    · have e : τ x = (1 - χ x) • g x := by rw [sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ χ.nonneg)).trans (hC x hx)
  have hiσ := fun z => (integrableOn_kernel k hp1 z hσ.continuous.continuousOn
    fun x hx => (hb x hx).1).1
  have hτc : ContinuousOn τ upperHalf := h.1.continuousOn.sub hσ.continuous.continuousOn
  have hsplit : halfTransform k g = fun z => u z / 2 + halfTransform k τ z := by
    funext z
    have e1 : ∫ x in upperHalf, σ x / (z - k x) = ∫ w, σ (z - w) / w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun e => hx (le_of_lt (α := ℝ) (hsub e)), zero_div],
        ← integral_sub_left_eq_self (fun x => σ x / (z - k x)) volume z]
      simp [k]
    have e2 := integral_add (hiσ z) (integrableOn_kernel k hp1 z hτc fun x hx => (hb x hx).2).1
    simp only [← add_div, hτ, add_sub_cancel] at e2
    rw [halfTransform, halfTransform, e2, hu', e1]
    field_simp
    rfl
  have hHolo : DifferentiableAt ℂ (halfTransform k τ) z₀ := by
    refine differentiableAt_halfTransform k hp1 hτc (fun x hx => (hb x hx).2)
      (show 0 < χ.rIn from χ.rIn_pos) fun x _ hx => ?_
    have : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hx.le)
    simp [τ, σ, this]
  have hd := ((hu.differentiable (by simp) z₀).hasFDerivAt.const_mul (2 : ℂ)⁻¹).add
    (hHolo.restrictScalars ℝ).hasFDerivAt
  have e : (fun z => u z / 2 + halfTransform k τ z) =
      ((fun z => (2 : ℂ)⁻¹ * u z) + halfTransform k τ) := by
    funext z
    simp [div_eq_inv_mul]
  rw [hsplit, e]
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have hb := hbar z₀
  rw [wirtingerBar, show σ z₀ = g z₀ by
    simp [σ, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]] at hb
  have h0 := fderiv_add_I_mul_fderiv_eq_zero hHolo
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination hb + h0

/-- The two transforms with the factor of `g` in their equations. -/
inductive TransformCase : (ℂ ≃ₗᵢ[ℝ] ℂ) → ℂ → Prop
  /-- The points are not moved. -/
  | refl : TransformCase (LinearIsometryEquiv.refl ℝ ℂ) 1
  /-- The points are conjugated. -/
  | conj : TransformCase Complex.conjLIE 0

variable {k : ℂ ≃ₗᵢ[ℝ] ℂ} {e : ℂ}

theorem TransformCase.map_one (hk : TransformCase k e) : k 1 = 1 := by
  cases hk <;> simp

theorem TransformCase.equation (hk : TransformCase k e) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℝ (halfTransform k g) z ∧
      fderiv ℝ (halfTransform k g) z 1 + I * fderiv ℝ (halfTransform k g) z I = e * g z := by
  cases hk
  · simpa using halfTransform_refl_equation hβ hβ2 h hz
  · have hd := differentiableAt_halfTransform_conj hβ hβ2 h hz
    exact ⟨hd.restrictScalars ℝ, by simpa using fderiv_add_I_mul_fderiv_eq_zero hd⟩

/-- The derivative of a transform, up to the boundary. -/
def transformDeriv (k : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  derivMap (halfTransform k (realDeriv g) z) (-I * (e * g z - halfTransform k (realDeriv g) z))

theorem hasFDerivWithinAt_halfTransform (hk : TransformCase k e) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) {z : ℂ} (hz : z ∈ upperHalf) :
    HasFDerivWithinAt (halfTransform k g) (transformDeriv k e g z) upperHalf z := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hin : ∀ y : ℂ, 0 < y.im → fderiv ℝ (halfTransform k g) y = transformDeriv k e g y := by
    intro y hy
    obtain ⟨hd, heq⟩ := hk.equation hβ hβ2 h hy
    have h1 : fderiv ℝ (halfTransform k g) y 1 = halfTransform k (realDeriv g) y := by
      refine HasDerivAt.unique ?_ (hasDerivAt_halfTransform_real k hk.map_one hβ hβ2 h y)
      have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (f := fun s : ℝ => y + s)
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add y) (by simp)
      simpa [Function.comp_def] using this
    rw [← derivMap_self (fderiv ℝ (halfTransform k g) y), transformDeriv, h1]
    congr 1
    rw [← heq, h1]
    linear_combination (fderiv ℝ (halfTransform k g) y I) * Complex.I_mul_I
  have hc : ContinuousOn (transformDeriv k e g) upperHalf := by
    have hT := (continuous_halfTransform k hβ hβ2 h.realDeriv).continuousOn (s := upperHalf)
    exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous.comp_continuousOn
      hT).add ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.mul h.1.continuousOn).sub hT)))
  rw [← closure_upperOpen]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hk.equation hβ hβ2 h hy).1.differentiableWithinAt)
    (convex_halfSpace_im_gt 0) hU
    (fun y _ => (continuous_halfTransform k hβ hβ2 h).continuousWithinAt) ?_
  refine Tendsto.congr' ?_ ((hc z hz).mono (fun y (hy : 0 < y.im) => hy.le))
  filter_upwards [self_mem_nhdsWithin] with y hy using (hin y hy).symm

/-- The transforms are smooth up to the boundary. -/
theorem contDiffOn_halfTransform (hk : TransformCase k e) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) : ContDiffOn ℝ ∞ (halfTransform k g) upperHalf := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing g with
  | zero => exact contDiffOn_zero.2 (continuous_halfTransform k hβ hβ2 h).continuousOn
  | succ n ih =>
    have hd := fun z hz => hasFDerivWithinAt_halfTransform hk hβ hβ2 h (z := z) hz
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin uniqueDiffOn_upperHalf]
    refine ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun z hz => (hd z hz).fderivWithin (uniqueDiffOn_upperHalf z hz)
    have hg : ContDiffOn ℝ n g upperHalf := h.1.of_le (by exact_mod_cast le_top)
    exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contDiff.comp_contDiffOn
      (ih h.realDeriv)).add
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.comp_contDiffOn
        (contDiffOn_const.mul ((contDiffOn_const.mul hg).sub (ih h.realDeriv))))

/-- The equation up to the boundary. -/
theorem halfTransform_equation (hk : TransformCase k e) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) {z : ℂ} (hz : z ∈ upperHalf) :
    fderivWithin ℝ (halfTransform k g) upperHalf z 1 +
      I * fderivWithin ℝ (halfTransform k g) upperHalf z I = e * g z := by
  rw [(hasFDerivWithinAt_halfTransform hk hβ hβ2 h hz).fderivWithin (uniqueDiffOn_upperHalf z hz)]
  simp only [transformDeriv, derivMap_apply, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
  linear_combination (-(e * g z - halfTransform k (realDeriv g) z)) * Complex.I_mul_I

/-- In strip coordinates a transform is bounded below the rate `1 - β`. -/
theorem isExpBelow_halfTransform (hk : TransformCase k e) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) : IsExpBelow (1 - β) fun w => halfTransform k g (Complex.exp w) := by
  intro n
  induction n generalizing g with
  | zero =>
    obtain ⟨p, C, hp, hC⟩ := exists_norm_halfTransform_le k hβ hβ2 h
    refine ⟨p - β, by linarith, isExpBound_zero_of_le
      ((continuous_halfTransform k hβ hβ2 h).comp Complex.continuous_exp).continuousOn
      (C := C) (R := 0) fun w _ _ => (hC _ (Complex.exp_ne_zero w)).trans (le_of_eq ?_)⟩
    rw [Complex.norm_exp, ← Real.exp_mul]
    ring_nf
  | succ n ih =>
    obtain ⟨δ₀, hδ₀, h0⟩ : ∃ δ, 0 < δ ∧
        IsExpBound 0 (1 - β - δ) fun w => halfTransform k g (Complex.exp w) := by
      obtain ⟨δ, hδ, hb⟩ := ih h
      exact ⟨δ, hδ, hb.mono (Nat.zero_le n) le_rfl⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := ih (h.add h.radialDeriv)
    obtain ⟨δ₂, hδ₂, h2⟩ := h.2 n
    set δ := min δ₀ (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
    have ha : IsExpBound n (1 - β - δ)
        fun w => halfTransform k (g + radialDeriv g) (Complex.exp w) :=
      h1.mono le_rfl (by linarith [min_le_left δ₁ δ₂, min_le_right δ₀ (min δ₁ δ₂)])
    have hb : IsExpBound n (1 - β - δ) fun w => I * halfTransform k (g + radialDeriv g)
        (Complex.exp w) + -I * e * ((starRingEnd ℂ) (Complex.exp w) * g (Complex.exp w)) :=
      (ha.const_mul I).add ((((isExpBound_conj_exp n).mul h2).mono le_rfl
        (by linarith [min_le_right δ₁ δ₂, min_le_right δ₀ (min δ₁ δ₂)])).const_mul (-I * e))
    refine ⟨δ, hδ, (h0.mono le_rfl (by linarith [min_le_left δ₀ (min δ₁ δ₂)])).succ_of_partials
      (fun w hw => ?_) ha hb⟩
    have hz := mapsTo_exp_upperHalf hw
    have hd := hasFDerivWithinAt_halfTransform hk hβ hβ2 h hz
    have hrad : transformDeriv k e g (Complex.exp w) (Complex.exp w) =
        halfTransform k (g + radialDeriv g) (Complex.exp w) := by
      have hray : MapsTo (fun r : ℝ => r • Complex.exp w) (Ioi 0) upperHalf := fun r hr => by
        simpa [upperHalf, Complex.exp_im] using mul_nonneg (le_of_lt hr)
          (mul_nonneg (Real.exp_pos w.re).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2))
      have hd' := (hd.comp_hasDerivWithinAt_of_eq (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).smul_const (Complex.exp w)).hasDerivWithinAt hray
        (by simp)).hasDerivAt (Ioi_mem_nhds one_pos)
      simpa using hd'.unique (hasDerivAt_halfTransform_radial k hβ hβ2 h (Complex.exp w))
    refine (hasFDerivWithinAt_comp_exp hd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [derivMap_apply, ← hrad]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', transformDeriv,
      derivMap_apply]
    generalize halfTransform k (realDeriv g) (Complex.exp w) = T
    generalize g (Complex.exp w) = G
    generalize Complex.exp w = z
    apply Complex.ext <;> simp <;> ring

end KnotContact

end
