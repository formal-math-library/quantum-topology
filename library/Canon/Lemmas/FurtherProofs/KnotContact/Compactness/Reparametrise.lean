/-
Holomorphic changes of the domain, and scalings of the covectors, of curves with edges on a cone.
-/
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Changes of the domain and scalings

A holomorphic change of the domain multiplies the gradient of a map by the absolute value of its
derivative and the energy density by the square of it; so curves remain curves, and their energy is
the same.  When the covectors are multiplied by a positive number, everything is as before for the
scaled target.

## Main results

* `KnotContact.Compactness.IsCurve.comp`, `KnotContact.Compactness.IsCurve.scale`: curves.
* `KnotContact.Compactness.gradientSize_comp`, `KnotContact.Compactness.gradientSize_scale`: their
  gradients.
* `KnotContact.Compactness.Target.energy_comp`, `KnotContact.Compactness.Target.energy_scale`: their
  energies.
* `KnotContact.Compactness.Target.halfAction_comp_affine`,
  `KnotContact.Compactness.Target.halfAction_scale`: the actions of half circles.
* `KnotContact.Compactness.isCurve_upperHalf_iff`: curves off the real line.
-/

open MeasureTheory Set
open scoped ContDiff Pointwise RealInnerProductSpace Topology

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {S S' D D' : Set ℂ} {u : ℂ → Phase}
  {h : ℂ → ℂ} {T : Target} {c : ℝ} {z : ℂ}

/-- The differential of a map after a holomorphic change of the domain. -/
theorem fderivWithin_comp_apply (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hS' : UniqueDiffOn ℝ S') (hD' : IsOpen D') (hh : DifferentiableOn ℂ h D')
    (hm : MapsTo h (D' ∩ S') (D ∩ S)) (hz : z ∈ D' ∩ S') (v : ℂ) :
    fderivWithin ℝ (u ∘ h) S' z v = fderivWithin ℝ u S (h z) (deriv h z * v) := by
  have hhz := (hh.differentiableAt (hD'.mem_nhds hz.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have huz : DifferentiableWithinAt ℝ u S (h z) := by
    have := (hu.differentiableOn (by simp)) _ (hm hz)
    rwa [inter_comm, differentiableWithinAt_inter (hD.mem_nhds (hm hz).1)] at this
  have key := (huz.hasFDerivWithinAt.mono inter_subset_right).comp z hhz.hasFDerivWithinAt hm
  rw [inter_comm, hasFDerivWithinAt_inter (hD'.mem_nhds hz.1)] at key
  rw [key.fderivWithin (hS' _ hz.2)]
  simp [mul_comm]

private theorem map_eq_re_add_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℂ →L[ℝ] E) (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- A curve after a holomorphic change of the domain is a curve. -/
theorem IsCurve.comp (hu : IsCurve J L S D u) (hJ : ∀ x ∈ punctured, ∀ v, J x (J x v) = -v)
    (hS' : UniqueDiffOn ℝ S') (hD' : IsOpen D') (hh : DifferentiableOn ℂ h D')
    (hm : MapsTo h (D' ∩ S') (D ∩ S)) (hf : MapsTo h (D' ∩ frontier S') (D ∩ frontier S)) :
    IsCurve J L S' D' (u ∘ h) where
  isOpen := hD'
  contDiffOn := hu.contDiffOn.comp
    (((hh.contDiffOn hD').restrict_scalars ℝ).mono inter_subset_left) hm
  mapsTo := hu.mapsTo.comp hm
  holomorphic z hz := by
    have h0 := hu.holomorphic _ (hm hz)
    have h1 := eq_neg_of_add_eq_zero_left h0
    have h2 : J (u (h z)) (fderivWithin ℝ u S (h z) 1) = fderivWithin ℝ u S (h z) Complex.I := by
      rw [h1, map_neg, hJ _ (hu.mapsTo (hm hz)), neg_neg]
    have e := fderivWithin_comp_apply hu.contDiffOn hu.isOpen hS' hD' hh hm hz
    rw [e, e, map_eq_re_add_im _ (deriv h z * 1), map_eq_re_add_im _ (deriv h z * Complex.I)]
    simp only [Function.comp_apply, map_add, map_smul, h2, mul_one, Complex.mul_I_re,
      Complex.mul_I_im]
    rw [h1]
    module
  boundary := hu.boundary.comp hf

private theorem norm_comp_of_forall_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℂ →L[ℝ] E} {a : ℂ} (hAB : ∀ v, B v = A (a * v)) : ‖B‖ = ‖a‖ * ‖A‖ := by
  refine le_antisymm (B.opNorm_le_bound (by positivity) fun v => ?_) ?_
  · rw [hAB]
    refine (A.le_opNorm _).trans_eq ?_
    rw [norm_mul]
    ring
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have : ‖A‖ ≤ ‖a‖⁻¹ * ‖B‖ := by
        refine A.opNorm_le_bound (by positivity) fun v => ?_
        have : A v = B (a⁻¹ * v) := by rw [hAB, mul_inv_cancel_left₀ ha]
        rw [this]
        refine (B.le_opNorm _).trans_eq ?_
        rw [norm_mul, norm_inv]
        ring
      rwa [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.2 ha)] at this

theorem gradientSize_comp (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hS' : UniqueDiffOn ℝ S') (hD' : IsOpen D') (hh : DifferentiableOn ℂ h D')
    (hm : MapsTo h (D' ∩ S') (D ∩ S)) (hz : z ∈ D' ∩ S') :
    gradientSize S' (u ∘ h) z = ‖deriv h z‖ * gradientSize S u (h z) := by
  have e := fderivWithin_comp_apply hu hD hS' hD' hh hm hz
  have key (P : Phase →L[ℝ] Space) : ‖P.comp (fderivWithin ℝ (u ∘ h) S' z)‖ =
      ‖deriv h z‖ * ‖P.comp (fderivWithin ℝ u S (h z))‖ :=
    norm_comp_of_forall_mul fun v => by simp [e]
  rw [gradientSize, gradientSize, key, key, Function.comp_apply]
  ring

theorem Target.density_comp (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hS' : UniqueDiffOn ℝ S') (hD' : IsOpen D') (hh : DifferentiableOn ℂ h D')
    (hm : MapsTo h (D' ∩ S') (D ∩ S)) (hz : z ∈ D' ∩ S') :
    T.density S' (u ∘ h) z = ‖deriv h z‖ ^ 2 * T.density S u (h z) := by
  have e := fderivWithin_comp_apply hu hD hS' hD' hh hm hz
  rw [Target.density, Target.density, e, e, map_eq_re_add_im _ (deriv h z * 1),
    map_eq_re_add_im _ (deriv h z * Complex.I), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Function.comp_apply, Target.area, liouvillePairing, mul_one, Complex.mul_I_re,
    Complex.mul_I_im, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- The energy does not change under an injective holomorphic change of the domain. -/
theorem Target.energy_comp (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hS' : UniqueDiffOn ℝ S') (hm' : MeasurableSet S') (hD' : IsOpen D')
    (hh : DifferentiableOn ℂ h D') (hi : InjOn h (D' ∩ S')) (hm : h '' (D' ∩ S') = D ∩ S) :
    T.energy S' D' (u ∘ h) = T.energy S D u := by
  have hm₁ : MapsTo h (D' ∩ S') (D ∩ S) := mapsTo_iff_image_subset.2 hm.subset
  rw [Target.energy, Target.energy, ← hm, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (hD'.measurableSet.inter hm') (fun z hz => ((hh.differentiableAt (hD'.mem_nhds
      hz.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun (hD'.measurableSet.inter hm') fun z hz => ?_
  have : (((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ)).det =
      ‖deriv h z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    exact congrArg LinearMap.det (LinearMap.ext fun v => by simp [mul_comm])
  rw [this, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Target.density_comp hu hD hS' hD' hh hm₁ hz]

/-- The points of a half circle. -/
theorem halfCircle_mem {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 Real.pi) (x : ℝ) :
    x + r * Complex.exp (t * Complex.I) ∈ upperHalf := by
  simpa [upperHalf, Complex.exp_ofReal_mul_I_im] using
    mul_nonneg hr (Real.sin_nonneg_of_mem_Icc ht)

theorem Target.halfAction_comp_affine {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (b x : ℝ) :
    T.halfAction (fun z => u (b + a * z)) x r = T.halfAction u (b + a * x) (a * r) := by
  have key {w : ℂ} (hw : w ∈ upperHalf) (v : ℂ) :
      fderivWithin ℝ (fun z => u (b + a * z)) upperHalf w v =
        fderivWithin ℝ u upperHalf (b + a * w) (a * v) := by
    let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')
    have he (w : ℂ) : e w = a * w := by
      change a • w = a * w
      simp
    have h1 : e ⁻¹' upperHalf = upperHalf := by
      ext w
      simp [upperHalf, he, mul_nonneg_iff_of_pos_left ha]
    have h2 : (b : ℂ) +ᵥ upperHalf = upperHalf := by
      ext w
      simp [upperHalf, mem_vadd_set_iff_neg_vadd_mem]
    have h3 := e.comp_right_fderivWithin (f := fun z => u (b + z)) (s := upperHalf) (x := w)
      (by rw [h1]; exact uniqueDiffWithinAt_upper hw)
    rw [h1, fderivWithin_comp_add_left, h2] at h3
    have h4 := congrArg (· v) h3
    simpa [Function.comp_def, he] using h4
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have e1 : (b : ℂ) + a * (x + r * Complex.exp (t * Complex.I)) =
      (b + a * x : ℝ) + (a * r : ℝ) * Complex.exp (t * Complex.I) := by
    push_cast
    ring
  simp only [key (halfCircle_mem hr.le ht x), e1]
  congr 2
  push_cast
  ring

/-- The differential of a map whose covectors are scaled. -/
theorem fderivWithin_scaleFibre (hc : 0 < c) (hz : UniqueDiffWithinAt ℝ S z) :
    fderivWithin ℝ (fun z => scaleFibre c (u z)) S z =
      (fibreScaling c).comp (fderivWithin ℝ u S z) :=
  let e : Phase ≃L[ℝ] Phase := (ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))
  e.comp_fderivWithin hz

theorem fibreScaling_apply (v : Phase) : fibreScaling c v = scaleFibre c v := rfl

theorem scaleFibre_inv_scaleFibre (hc : c ≠ 0) (x : Phase) :
    scaleFibre c⁻¹ (scaleFibre c x) = x := by
  rw [scaleFibre_scaleFibre, inv_mul_cancel₀ hc]
  simp [scaleFibre]

/-- A curve whose covectors are scaled is a curve for the scaled target. -/
theorem IsCurve.scale (hu : IsCurve T.acs L S D u) (hS : UniqueDiffOn ℝ S) (hc : 0 < c)
    (hL : ∀ x ∈ L, scaleFibre c x ∈ L) :
    IsCurve (T.scale c⁻¹).acs L S D (fun z => scaleFibre c (u z)) where
  isOpen := hu.isOpen
  contDiffOn := (fibreScaling c).contDiff.comp_contDiffOn hu.contDiffOn
  mapsTo z hz := smul_ne_zero hc.ne' (hu.mapsTo hz)
  holomorphic z hz := by
    have h0 := congrArg (fibreScaling c) (hu.holomorphic z hz)
    rw [map_add, map_zero] at h0
    simpa [fderivWithin_scaleFibre hc (hS z hz.2), Target.scale, fibreScaling_apply,
      scaleFibre_inv_scaleFibre hc.ne'] using h0
  boundary z hz := hL _ (hu.boundary hz)

theorem gradientSize_scale (hS : UniqueDiffOn ℝ S) (hc : 0 < c) (hz : z ∈ S) :
    gradientSize S (fun z => scaleFibre c (u z)) z = gradientSize S u z := by
  have h1 : (ContinuousLinearMap.fst ℝ Space Space).comp
      ((fibreScaling c).comp (fderivWithin ℝ u S z)) =
        (ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ u S z) := rfl
  have h2 : (ContinuousLinearMap.snd ℝ Space Space).comp
      ((fibreScaling c).comp (fderivWithin ℝ u S z)) =
        c • (ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ u S z) := rfl
  rw [gradientSize, gradientSize, fderivWithin_scaleFibre hc (hS z hz), h1, h2, norm_smul,
    scaleFibre, norm_smul, mul_inv, Real.norm_of_nonneg hc.le]
  field_simp

theorem Target.density_scale (hT : DifferentiableOn ℝ T.weight punctured)
    (hS : UniqueDiffOn ℝ S) (hc : 0 < c) (hz : z ∈ S) (hu : u z ∈ punctured) :
    (T.scale c⁻¹).density S (fun z => scaleFibre c (u z)) z = T.density S u z := by
  have hp : IsOpen punctured := isOpen_ne.preimage continuous_snd
  have h1 : HasFDerivAt (T.scale c⁻¹).weight
      (c⁻¹ • (fderiv ℝ T.weight (u z)).comp (fibreScaling c⁻¹)) (scaleFibre c (u z)) := by
    have h2 := (hT.differentiableAt (hp.mem_nhds hu)).hasFDerivAt
    rw [← scaleFibre_inv_scaleFibre hc.ne' (u z)] at h2
    have h3 := (h2.comp _ (fibreScaling c⁻¹).hasFDerivAt).const_smul c⁻¹
    rwa [scaleFibre_inv_scaleFibre hc.ne'] at h3
  have h2 : (T.scale c⁻¹).weight (scaleFibre c (u z)) = c⁻¹ * T.weight (u z) := by
    simp only [Target.scale, scaleFibre_inv_scaleFibre hc.ne']
  rw [Target.density, Target.density, Target.area, Target.area, h1.fderiv, h2,
    fderivWithin_scaleFibre hc (hS z hz)]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, fibreScaling_apply,
    scaleFibre_inv_scaleFibre hc.ne']
  simp only [liouvillePairing, scaleFibre, real_inner_smul_left, smul_eq_mul]
  field_simp

theorem Target.energy_scale (hT : DifferentiableOn ℝ T.weight punctured)
    (hS : UniqueDiffOn ℝ S) (hS' : MeasurableSet S) (hc : 0 < c) (hD : IsOpen D)
    (hu : MapsTo u (D ∩ S) punctured) :
    (T.scale c⁻¹).energy S D (fun z => scaleFibre c (u z)) = T.energy S D u :=
  setLIntegral_congr_fun (hD.measurableSet.inter hS') fun z hz => by
    rw [density_scale hT hS hc hz.2 (hu hz)]

theorem Target.halfAction_scale {r : ℝ} (hc : 0 < c) (hr : 0 < r) (x : ℝ) :
    (T.scale c⁻¹).halfAction (fun z => scaleFibre c (u z)) x r = T.halfAction u x r := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have h1 := fderivWithin_scaleFibre (u := u) hc
    (uniqueDiffWithinAt_upper (halfCircle_mem hr.le ht x))
  simp only [upperHalf, Target.form, Target.scale, scaleFibre_inv_scaleFibre hc.ne'] at h1 ⊢
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, fibreScaling_apply, scaleFibre, real_inner_smul_left]
  field_simp

theorem upperHalf_mem_nhds (hz : 0 < z.im) : upperHalf ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
    fun _ h => le_of_lt (α := ℝ) h

theorem fderivWithin_upperHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
    (hz : 0 < z.im) : fderivWithin ℝ g upperHalf z = fderiv ℝ g z :=
  fderivWithin_of_mem_nhds (upperHalf_mem_nhds hz)

/-- A curve on a domain is a curve on another one that is the same nearby. -/
theorem IsCurve.congr_domain (hu : IsCurve J L S D u) (h1 : D ∩ S' = D ∩ S)
    (h2 : D ∩ frontier S' = D ∩ frontier S)
    (h3 : ∀ z ∈ D ∩ S, fderivWithin ℝ u S' z = fderivWithin ℝ u S z) : IsCurve J L S' D u where
  isOpen := hu.isOpen
  contDiffOn := h1 ▸ hu.contDiffOn
  mapsTo := h1 ▸ hu.mapsTo
  holomorphic z hz := by
    rw [h1] at hz
    rw [h3 z hz]
    exact hu.holomorphic z hz
  boundary := h2 ▸ hu.boundary

/-- Off the real line the closed half plane may be replaced by the plane. -/
theorem isCurve_upperHalf_iff (hD : ∀ z ∈ D, 0 < z.im) :
    IsCurve J L upperHalf D u ↔ IsCurve J L univ D u := by
  have h1 : D ∩ upperHalf = D ∩ univ := by
    rw [inter_univ, inter_eq_left]
    exact fun z hz => (hD z hz).le
  have h2 : D ∩ frontier upperHalf = D ∩ frontier univ := by
    rw [frontier_univ, inter_empty, upperHalf, Complex.frontier_setOfPred_le_im]
    exact disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun z hz hz' => (hD z hz).ne' hz')
  have h3 (z : ℂ) (hz : z ∈ D) : fderivWithin ℝ u upperHalf z = fderivWithin ℝ u univ z := by
    rw [fderivWithin_upperHalf (hD z hz), fderivWithin_univ]
  exact ⟨fun h => h.congr_domain h1.symm h2.symm fun z hz => (h3 z hz.1).symm,
    fun h => h.congr_domain h1 h2 fun z hz => h3 z hz.1⟩

theorem IsBoundedCurve.comp {R : ℝ} (hu : IsBoundedCurve T L R S D u)
    (hJ : ∀ x ∈ punctured, ∀ v, T.acs x (T.acs x v) = -v) (hS' : UniqueDiffOn ℝ S')
    (hD' : IsOpen D') (hh : DifferentiableOn ℂ h D') (hm : MapsTo h (D' ∩ S') (D ∩ S))
    (hf : MapsTo h (D' ∩ frontier S') (D ∩ frontier S)) :
    IsBoundedCurve T L R S' D' (u ∘ h) where
  toIsCurve := hu.toIsCurve.comp hJ hS' hD' hh hm hf
  norm_le _ hz := hu.norm_le _ (hm hz)

theorem IsBoundedCurve.scale {R : ℝ} (hu : IsBoundedCurve T L R S D u) (hS : UniqueDiffOn ℝ S)
    (hc : 0 < c) (hL : ∀ x ∈ L, scaleFibre c x ∈ L) :
    IsBoundedCurve (T.scale c⁻¹) L R S D (fun z => scaleFibre c (u z)) where
  toIsCurve := hu.toIsCurve.scale hS hc hL
  norm_le := hu.norm_le

theorem relDist_scaleFibre (hc : 0 < c) (x y : Phase) :
    relDist (scaleFibre c x) (scaleFibre c y) = relDist x y := by
  simp only [relDist, scaleFibre, ← smul_sub, norm_smul, mul_inv, Real.norm_of_nonneg hc.le]
  field_simp

end KnotContact.Compactness
