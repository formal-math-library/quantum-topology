/-
The Cauchy transform of a weighted function on the closed upper half plane.
-/
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.KnotContact.HalfPlane.KernelBound
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The Cauchy transform on the half plane

For a smooth function `g` on the closed upper half plane that decays faster than `|z| ^ (-β)` with
all derivatives in strip coordinates, `1 ≤ β < 2`, the transforms `(2π)⁻¹ ∫ g x / (z - k x)` for
`k` the identity or the conjugation are smooth up to the boundary.  The first solves
`∂u/∂x + i ∂u/∂y = g`, the second is holomorphic, and both grow more slowly than `|z| ^ (1 - β)`.

The derivatives along the boundary and along the rays are transforms of derivatives of `g`, which
gives the derivatives of all orders by induction.
-/

open MeasureTheory Set Metric Filter StableMappingClass.Moduli
open scoped ContDiff Topology Real Pointwise
open Complex (I)

noncomputable section

namespace KnotContact

/-- The transform of `g` on the upper half plane with the points moved by `k`. -/
def halfTransform (k : ℂ ≃ₗᵢ[ℝ] ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ x in upperHalf, g x / (z - k x)

/-- A smooth function on the closed half plane that decays faster than `|z| ^ (-β)`, with all
derivatives in strip coordinates. -/
def IsSymbol (β : ℝ) (g : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ g upperHalf ∧ IsExpBelow (-β) fun w => g (Complex.exp w)

/-- The derivative along the boundary. -/
def realDeriv (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderivWithin ℝ g upperHalf z 1

/-- The derivative along the rays from the origin. -/
def radialDeriv (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderivWithin ℝ g upperHalf z z

theorem measurableSet_upperHalf : MeasurableSet upperHalf :=
  measurableSet_le measurable_const Complex.measurable_im

theorem uniqueDiffOn_upperHalf : UniqueDiffOn ℝ upperHalf :=
  fun _ hz => uniqueDiffWithinAt_upper hz

theorem mapsTo_exp_upperHalf : MapsTo Complex.exp endStrip upperHalf := fun w hw => by
  simp only [upperHalf, mem_ofPred_eq, Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)

theorem upperHalf_mem_nhds {z : ℂ} (hz : 0 < z.im) : upperHalf ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
    fun _ h => le_of_lt (α := ℝ) h

/-- The chain rule at the exponential of a point of the strip. -/
theorem hasFDerivWithinAt_comp_exp {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ}
    (h : HasFDerivWithinAt g L upperHalf (Complex.exp w)) :
    HasFDerivWithinAt (fun v => g (Complex.exp v))
      (L.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w))) endStrip w := by
  refine (h.comp w ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    mapsTo_exp_upperHalf).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

variable {β : ℝ} {g : ℂ → ℂ}

theorem IsSymbol.hasFDerivWithinAt (h : IsSymbol β g) {z : ℂ} (hz : z ∈ upperHalf) :
    HasFDerivWithinAt g (fderivWithin ℝ g upperHalf z) upperHalf z :=
  ((h.1 z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt

theorem IsSymbol.fderiv_comp_exp (h : IsSymbol β g) {w : ℂ} (hw : w ∈ endStrip) (v : ℂ) :
    fderivWithin ℝ (fun u => g (Complex.exp u)) endStrip w v =
      fderivWithin ℝ g upperHalf (Complex.exp w) (Complex.exp w * v) := by
  rw [(hasFDerivWithinAt_comp_exp (h.hasFDerivWithinAt (mapsTo_exp_upperHalf hw))).fderivWithin
    (uniqueDiffOn_endStrip w hw)]
  rfl

theorem IsSymbol.add {g' : ℂ → ℂ} (h : IsSymbol β g) (h' : IsSymbol β g') :
    IsSymbol β (g + g') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem IsSymbol.clm_comp (h : IsSymbol β g) (L : ℂ →L[ℝ] ℂ) : IsSymbol β fun z => L (g z) :=
  ⟨L.contDiff.comp_contDiffOn h.1, h.2.clm_comp L⟩

theorem IsSymbol.radialDeriv (h : IsSymbol β g) : IsSymbol β (radialDeriv g) := by
  refine ⟨((h.1.fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply contDiffOn_id),
    (h.2.fderiv.clm_comp (ContinuousLinearMap.apply ℝ ℂ 1)).congr fun w hw => ?_⟩
  simp [KnotContact.radialDeriv, h.fderiv_comp_exp hw]

theorem IsSymbol.realDeriv (h : IsSymbol β g) : IsSymbol β (realDeriv g) := by
  refine ⟨((h.1.fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply contDiffOn_const), ?_⟩
  have hb : IsExpBelow (-β - 1) fun w =>
      fderivWithin ℝ (fun u => g (Complex.exp u)) endStrip w (Complex.exp (((-1 : ℝ) : ℂ) * w)) :=
    fun n => by
      obtain ⟨δ, hδ, hb⟩ := h.2.fderiv n
      refine ⟨δ, hδ, ?_⟩
      have := hb.bilinear (isExpBound_exp (-1) n) (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℂ))
      simpa [sub_right_comm, sub_eq_add_neg, add_right_comm] using this
  refine (hb.mono (by linarith)).congr fun w hw => ?_
  simp only [h.fderiv_comp_exp hw, ← Complex.exp_add]
  simp [KnotContact.realDeriv]

/-- A continuous function on the half plane with the rate `γ` in strip coordinates at infinity is
at most a multiple of `(1 + |z|) ^ γ`. -/
theorem exists_norm_le_of_expBound {γ : ℝ} (hc : ContinuousOn g upperHalf)
    (hb : IsExpBound 0 γ fun w => g (Complex.exp w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ upperHalf, ‖g z‖ ≤ C * (1 + ‖z‖) ^ γ := by
  obtain ⟨C, R, hC⟩ := hb.norm_le
  set S := max R 0
  have hK : IsCompact (upperHalf ∩ closedBall 0 (Real.exp S)) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hcw : ContinuousOn (fun z => ‖g z‖ / (1 + ‖z‖) ^ γ)
      (upperHalf ∩ closedBall 0 (Real.exp S)) :=
    ((hc.mono inter_subset_left).norm).div
      ((Continuous.rpow_const (by fun_prop) fun z => Or.inl (by positivity)).continuousOn)
      fun z _ => by positivity
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcw).bddAbove
  refine ⟨max M (max C 0 * 2 ^ |γ|),
    le_max_of_le_right (mul_nonneg (le_max_right _ _) (by positivity)), fun z hz => ?_⟩
  rw [← div_le_iff₀ (by positivity)]
  rcases le_or_gt ‖z‖ (Real.exp S) with hs | hs
  · exact le_max_of_le_left (hM ⟨z, ⟨hz, mem_closedBall_zero_iff.2 hs⟩, rfl⟩)
  · have hpos : 0 < ‖z‖ := (Real.exp_pos _).trans hs
    have hS : S ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hpos).2 hs.le
    have hstrip : Complex.log z ∈ endStrip := by
      simp only [endStrip, mem_ofPred_eq, Complex.log_im]
      exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
    have hg := hC _ hstrip (by rw [Complex.log_re]; exact (le_max_left R 0).trans hS)
    rw [Complex.log_re, Complex.exp_log (norm_pos_iff.1 hpos), mul_comm γ,
      ← Real.rpow_def_of_pos hpos] at hg
    have h2 : ‖g z‖ ≤ max C 0 * ‖z‖ ^ γ :=
      hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    refine le_max_of_le_right ((div_le_div_of_nonneg_right h2 (by positivity)).trans ?_)
    rw [mul_div_assoc, ← Real.div_rpow hpos.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ (1 + ‖z‖) / ‖z‖ := by rw [le_div_iff₀ hpos]; linarith
    rw [← inv_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_abs γ)).trans
      (Real.rpow_le_rpow (by positivity) ?_ (abs_nonneg _))
    rw [div_le_iff₀ hpos]
    linarith [Real.one_le_exp (le_max_right R 0)]

/-- A symbol is at most a multiple of `(1 + |z|) ^ (-p)` for some `p` between `β` and `2`. -/
theorem IsSymbol.exists_le (hβ : β < 2) (h : IsSymbol β g) :
    ∃ p C : ℝ, β < p ∧ p < 2 ∧ 0 ≤ C ∧ ∀ z ∈ upperHalf, ‖g z‖ ≤ C * (1 + ‖z‖) ^ (-p) := by
  obtain ⟨δ, hδ, hb⟩ := h.2 0
  set p := min (β + δ) ((β + 2) / 2)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_expBound h.1.continuousOn
    (hb.mono (γ' := -p) le_rfl (by linarith [min_le_left (β + δ) ((β + 2) / 2)]))
  exact ⟨p, C, lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith),
    hC0, hC⟩

/-- The kernel against a bounded weight is integrable on the half plane. -/
theorem integrableOn_kernel (k : ℂ ≃ₗᵢ[ℝ] ℂ) {p C : ℝ} (hp : 1 < p) (z : ℂ)
    (hm : ContinuousOn g upperHalf) (hg : ∀ x ∈ upperHalf, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    IntegrableOn (fun x => g x / (z - k x)) upperHalf ∧
      ‖∫ x in upperHalf, g x / (z - k x)‖ ≤ C * ∫ y : ℂ, (1 + ‖y‖) ^ (-p) / ‖z - y‖ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hg 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp))
    simpa using this
  have hk := k.measurePreserving
  have he := k.toHomeomorph.measurableEmbedding
  have hi : Integrable fun x : ℂ => C * ((1 + ‖x‖) ^ (-p) / ‖z - k x‖) := by
    have := ((hk.integrable_comp_emb he).2 (integrable_weight_div hp z)).const_mul C
    simpa [Function.comp_def, LinearIsometryEquiv.norm_map] using this
  have hle : ∀ x ∈ upperHalf, ‖g x / (z - k x)‖ ≤ C * ((1 + ‖x‖) ^ (-p) / ‖z - k x‖) := by
    intro x hx
    rw [norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hg x hx) (norm_nonneg _)
  refine ⟨hi.integrableOn.mono' ((hm.aestronglyMeasurable measurableSet_upperHalf).div₀
    (k.continuous.measurable.const_sub z).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_upperHalf).mono hle), ?_⟩
  refine (norm_integral_le_of_norm_le hi.integrableOn
    ((ae_restrict_mem measurableSet_upperHalf).mono hle)).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun x => by positivity)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  simpa [LinearIsometryEquiv.norm_map] using
    hk.integral_comp he fun y => (1 + ‖y‖) ^ (-p) / ‖z - y‖

/-- The weight at a moved point. -/
theorem weight_shift {p : ℝ} (hp : 0 ≤ p) {a b : ℂ} :
    (1 + ‖a‖) ^ (-p) ≤ (1 + ‖b‖) ^ p * (1 + ‖a + b‖) ^ (-p) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    ← Real.inv_rpow (by positivity), ← Real.div_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_add_le a b, norm_nonneg a, norm_nonneg b]

/-- The transforms are continuous on the plane. -/
theorem continuous_halfTransform (k : ℂ ≃ₗᵢ[ℝ] ℂ) (hβ : 1 ≤ β) (hβ2 : β < 2) (h : IsSymbol β g) :
    Continuous (halfTransform k g) := by
  obtain ⟨p, C, hp, -, hC0, hC⟩ := h.exists_le hβ2
  have hp1 : 1 < p := hβ.trans_lt hp
  set G : ℂ → ℂ := fun y => upperHalf.indicator g (k.symm y) with hG
  have hk := k.symm.measurePreserving
  have he := k.symm.toHomeomorph.measurableEmbedding
  have hGm : Measurable G := by
    show Measurable (upperHalf.indicator g ∘ k.symm)
    refine Measurable.comp ?_ k.symm.continuous.measurable
    classical
    rw [← piecewise_eq_indicator]
    exact h.1.continuousOn.measurable_piecewise continuousOn_const measurableSet_upperHalf
  have hGle : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ (-p) := fun y => by
    by_cases hy : k.symm y ∈ upperHalf
    · simpa [G, indicator_of_mem hy] using hC _ hy
    · simp [G, indicator_of_notMem hy]
      positivity
  have heq : ∀ z, halfTransform k g z = (2 * π : ℂ)⁻¹ * ∫ y, G (z - y) / y := fun z => by
    rw [halfTransform, ← integral_indicator measurableSet_upperHalf,
      ← integral_sub_left_eq_self (fun y => G (z - y) / y) volume z]
    congr 1
    refine Eq.trans ?_ (k.measurePreserving.integral_comp k.toHomeomorph.measurableEmbedding
      fun y => G (z - (z - y)) / (z - y))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ upperHalf <;> simp [G, hx]
  rw [funext heq]
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun z₀ => ?_)
  refine continuousAt_of_dominated
    (bound := fun y => C * (2 + ‖z₀‖) ^ p * ((1 + ‖y‖) ^ (-p) / ‖(0 : ℂ) - y‖))
    (Eventually.of_forall fun z => ((hGm.comp (measurable_const.sub measurable_id)).div
      measurable_id).aestronglyMeasurable) ?_ ((integrable_weight_div hp1 0).const_mul _) ?_
  · filter_upwards [closedBall_mem_nhds z₀ one_pos] with z hz
    refine ae_of_all _ fun y => ?_
    rw [norm_div, zero_sub, norm_neg, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hGle _).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    refine (weight_shift (a := z - y) (b := -z) (by linarith)).trans ?_
    rw [show z - y + -z = -y by ring, norm_neg, norm_neg]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      (by positivity)
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z z₀]
  · have hnull : volume {y : ℂ | (k.symm (z₀ - y)).im = 0} = 0 := by
      have h1 : volume {x : ℂ | x.im = 0} = 0 := by
        have e : {x : ℂ | x.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
          ext x; simp
        rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet]
        simp [Measure.volume_eq_prod]
      have hm : MeasurePreserving (fun y : ℂ => k.symm (z₀ - y)) volume volume :=
        hk.comp (Measure.measurePreserving_sub_left volume z₀)
      exact (hm.measure_preimage
        (measurableSet_eq_fun Complex.measurable_im measurable_const).nullMeasurableSet).trans h1
    filter_upwards [compl_mem_ae_iff.2 hnull] with y hy
    refine ContinuousAt.div_const ?_ y
    set x := k.symm (z₀ - y) with hx
    have hcx : ContinuousAt (upperHalf.indicator g) x := by
      rcases lt_or_gt_of_ne (show x.im ≠ 0 from hy) with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hlt] with v hv
        exact (indicator_of_notMem (show v ∉ upperHalf from not_le.2 (show v.im < 0 from hv)) g).symm
      · refine (h.1.continuousOn.continuousAt (upperHalf_mem_nhds hgt)).congr ?_
        filter_upwards [upperHalf_mem_nhds hgt] with v hv
        exact (indicator_of_mem hv g).symm
    exact hcx.comp (f := fun z => k.symm (z - y)) (by fun_prop)

/-- The transform at a point moved along the real axis. -/
theorem halfTransform_add_real (k : ℂ ≃ₗᵢ[ℝ] ℂ) (hk : k 1 = 1) (z : ℂ) (s : ℝ) :
    halfTransform k g (z + s) = (2 * π : ℂ)⁻¹ * ∫ x in upperHalf, g (x + s) / (z - k x) := by
  rw [halfTransform]
  have he := (MeasurableEquiv.addRight (s : ℂ)).measurableEmbedding
  rw [← (measurePreserving_add_right volume (s : ℂ)).setIntegral_preimage_emb he]
  congr 1
  have hpre : (fun x : ℂ => x + s) ⁻¹' upperHalf = upperHalf := by
    ext x; simp [upperHalf]
  rw [hpre]
  refine setIntegral_congr_fun measurableSet_upperHalf fun x _ => ?_
  have : k (s : ℂ) = s := by
    rw [show (s : ℂ) = s • (1 : ℂ) by simp, map_smul, hk]
  simp [map_add, this]

/-- The derivative along the boundary is the transform of that derivative. -/
theorem hasDerivAt_halfTransform_real (k : ℂ ≃ₗᵢ[ℝ] ℂ) (hk : k 1 = 1) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) (z : ℂ) :
    HasDerivAt (fun s : ℝ => halfTransform k g (z + s)) (halfTransform k (realDeriv g) z) 0 := by
  rw [funext (halfTransform_add_real (g := g) k hk z), halfTransform]
  refine HasDerivAt.const_mul _ ?_
  obtain ⟨p, C, hp, -, hC0, hC⟩ := h.realDeriv.exists_le hβ2
  obtain ⟨p₀, C₀, hp₀, -, -, hC₀⟩ := h.exists_le hβ2
  have hmap : ∀ s : ℝ, MapsTo (fun x : ℂ => x + s) upperHalf upperHalf := fun s x hx => by
    simpa [upperHalf] using hx
  have hm : ∀ {f : ℂ → ℂ}, ContinuousOn f upperHalf → ∀ s : ℝ,
      AEStronglyMeasurable (fun x => f (x + s) / (z - k x)) (volume.restrict upperHalf) :=
    fun hf s => ((hf.comp (by fun_prop) (hmap s)).aestronglyMeasurable
      measurableSet_upperHalf).div₀ (k.continuous.measurable.const_sub z).aestronglyMeasurable
  have hb : Integrable fun x : ℂ => C * 2 ^ p * ((1 + ‖x‖) ^ (-p) / ‖z - k x‖) := by
    have := ((k.measurePreserving.integrable_comp_emb k.toHomeomorph.measurableEmbedding).2
      (integrable_weight_div (hβ.trans_lt hp) z)).const_mul (C * 2 ^ p)
    simpa [Function.comp_def, LinearIsometryEquiv.norm_map] using this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) x => g (x + s) / (z - k x))
    (F' := fun s x => realDeriv g (x + s) / (z - k x))
    (bound := fun x => C * 2 ^ p * ((1 + ‖x‖) ^ (-p) / ‖z - k x‖))
    (ball_mem_nhds 0 one_pos) (Eventually.of_forall fun s => hm h.1.continuousOn s)
    (by simpa [IntegrableOn] using
      (integrableOn_kernel k (hβ.trans_lt hp₀) z h.1.continuousOn hC₀).1)
    (hm h.realDeriv.1.continuousOn 0) ?_ hb.integrableOn ?_).2.congr_deriv ?_
  · filter_upwards [ae_restrict_mem measurableSet_upperHalf] with x hx s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    rw [norm_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hC _ (hmap s hx)).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((weight_shift (b := -(s : ℂ)) (by linarith)).trans ?_) hC0
    rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_upperHalf] with x hx s _
    refine HasDerivAt.div_const ?_ _
    have := (h.hasFDerivWithinAt (hmap s hx)).comp_hasDerivWithinAt (t := upperHalf)
      (f := fun r : ℝ => x + r) (s := univ) s
      (((hasDerivAt_id s).ofReal_comp).const_add x).hasDerivWithinAt (fun r _ => hmap r hx)
    simpa [realDeriv, hasDerivWithinAt_univ, Function.comp_def] using this
  · simp

/-- The transform at a point moved along its ray. -/
theorem halfTransform_smul (k : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    halfTransform k g (r • z) =
      (2 * π : ℂ)⁻¹ * ∫ x in upperHalf, r • g (r • x) / (z - k x) := by
  have hH : r • upperHalf = upperHalf := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp [upperHalf, inv_pos.2 hr]
  set F : ℂ → ℂ := fun y => g y / (r • z - k y) with hF
  have hpt : ∀ x, r • g (r • x) / (z - k x) = (r ^ 2) • F (r • x) := fun x => by
    simp only [hF]
    rw [show k (r • x) = r • k x from map_smul k r x]
    simp only [Complex.real_smul]
    rcases eq_or_ne (z - k x) 0 with e | e
    · simp [e, ← mul_sub]
    · push_cast
      field_simp
  have e2 := Measure.setIntegral_comp_smul_of_pos (μ := volume) F upperHalf hr
  rw [hH, Complex.finrank_real_complex] at e2
  simp only [hpt, integral_smul]
  rw [e2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, halfTransform]

/-- The derivative along the rays is the transform of `g` plus that derivative. -/
theorem hasDerivAt_halfTransform_radial (k : ℂ ≃ₗᵢ[ℝ] ℂ) (hβ : 1 ≤ β) (hβ2 : β < 2)
    (h : IsSymbol β g) (z : ℂ) :
    HasDerivAt (fun r : ℝ => halfTransform k g (r • z))
      (halfTransform k (g + radialDeriv g) z) 1 := by
  have hev : (fun r : ℝ => halfTransform k g (r • z)) =ᶠ[𝓝 1]
      fun r => (2 * π : ℂ)⁻¹ * ∫ x in upperHalf, r • g (r • x) / (z - k x) := by
    filter_upwards [lt_mem_nhds one_pos] with r hr using halfTransform_smul k z hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine HasDerivAt.const_mul _ ?_
  obtain ⟨p, C, hp, -, hC0, hC⟩ := h.exists_le hβ2
  obtain ⟨q, D, hq, -, hD0, hD⟩ := h.radialDeriv.exists_le hβ2
  have hmap : ∀ r : ℝ, 0 ≤ r → MapsTo (fun x : ℂ => r • x) upperHalf upperHalf := fun r hr x hx => by
    simpa [upperHalf] using mul_nonneg hr hx
  have hker : ∀ {p : ℝ}, 1 < p → Integrable fun x : ℂ => (1 + ‖x‖) ^ (-p) / ‖z - k x‖ := fun hp => by
    simpa [Function.comp_def, LinearIsometryEquiv.norm_map] using
      (k.measurePreserving.integrable_comp_emb k.toHomeomorph.measurableEmbedding).2
        (integrable_weight_div hp z)
  have hscale : ∀ {p r : ℝ} {x : ℂ}, 0 ≤ p → 1 / 2 ≤ r →
      (1 + ‖r • x‖) ^ (-p) ≤ 2 ^ p * (1 + ‖x‖) ^ (-p) := fun {p r x} hp hr => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.inv_rpow (by positivity),
      ← Real.div_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (r : ℝ) x => r • g (r • x) / (z - k x))
    (F' := fun r x => (g (r • x) + radialDeriv g (r • x)) / (z - k x))
    (bound := fun x => C * 2 ^ p * ((1 + ‖x‖) ^ (-p) / ‖z - k x‖) +
      D * 2 ^ q * ((1 + ‖x‖) ^ (-q) / ‖z - k x‖))
    (ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    (by simpa [IntegrableOn] using
      (integrableOn_kernel k (hβ.trans_lt hp) z h.1.continuousOn hC).1) ?_ ?_
    (((hker (hβ.trans_lt hp)).const_mul _).add ((hker (hβ.trans_lt hq)).const_mul _)).integrableOn
    ?_).2.congr_deriv (by simp)
  · filter_upwards [lt_mem_nhds one_pos] with r hr
    exact ((h.1.continuousOn.comp (by fun_prop) (hmap r hr.le)).const_smul r
      |>.aestronglyMeasurable measurableSet_upperHalf).div₀
      (k.continuous.measurable.const_sub z).aestronglyMeasurable
  · exact (((h.add h.radialDeriv).1.continuousOn.comp (by fun_prop)
      (hmap 1 zero_le_one)).aestronglyMeasurable measurableSet_upperHalf).div₀
      (k.continuous.measurable.const_sub z).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_upperHalf] with x hx r hr
    rw [mem_ball, Real.dist_eq, abs_lt] at hr
    have hr' : 1 / 2 ≤ r := by linarith
    rw [norm_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_assoc, mul_assoc]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
    · exact (hC _ (hmap r (by linarith) hx)).trans
        (mul_le_mul_of_nonneg_left (hscale (by linarith) hr') hC0)
    · exact (hD _ (hmap r (by linarith) hx)).trans
        (mul_le_mul_of_nonneg_left (hscale (by linarith) hr') hD0)
  · filter_upwards [ae_restrict_mem measurableSet_upperHalf] with x hx r hr
    rw [mem_ball, Real.dist_eq, abs_lt] at hr
    refine HasDerivAt.div_const ?_ _
    have hd := ((h.hasFDerivWithinAt (hmap r (by linarith) hx)).comp_hasDerivWithinAt
      (t := upperHalf) (f := fun s : ℝ => s • x) (s := Ioi 0) r
      ((hasDerivAt_id r).smul_const x).hasDerivWithinAt (fun s hs => hmap s (le_of_lt hs) hx)
      ).hasDerivAt (Ioi_mem_nhds (by linarith))
    refine (((hasDerivAt_id r).smul hd)).congr_deriv ?_
    simp [radialDeriv, ← map_smul, add_comm]

/-- Away from the support the transform is holomorphic. -/
theorem differentiableAt_halfTransform (k : ℂ ≃ₗᵢ[ℝ] ℂ) {p C r : ℝ} (hp : 1 < p) {z₀ : ℂ}
    (hm : ContinuousOn g upperHalf) (hg : ∀ x ∈ upperHalf, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-p))
    (hr : 0 < r) (hs : ∀ x ∈ upperHalf, ‖z₀ - k x‖ < r → g x = 0) :
    DifferentiableAt ℂ (halfTransform k g) z₀ := by
  have hi := (integrableOn_kernel k hp z₀ hm hg).1
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x => g x / (z - k x))
      (volume.restrict upperHalf) := fun z =>
    (hm.aestronglyMeasurable measurableSet_upperHalf).div₀
      (k.continuous.measurable.const_sub z).aestronglyMeasurable
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) x => g x / (z - k x)) (F' := fun z x => -g x / (z - k x) ^ 2)
    (bound := fun x => 4 / r * ‖g x / (z₀ - k x)‖) (ball_mem_nhds z₀ (half_pos hr))
    (Eventually.of_forall hmeas) hi ?_ ?_ (hi.norm.const_mul _) ?_).2.differentiableAt).const_mul _
  · exact (hm.aestronglyMeasurable measurableSet_upperHalf).neg.div₀
      ((k.continuous.measurable.const_sub z₀).pow_const 2).aestronglyMeasurable
  all_goals
    filter_upwards [ae_restrict_mem measurableSet_upperHalf] with x hx z hz
    rw [mem_ball, dist_eq_norm] at hz
    by_cases hzero : g x = 0
  · simp [hzero]
  · have hfar : r ≤ ‖z₀ - k x‖ := le_of_not_gt fun e => hzero (hs x hx e)
    have h1 : ‖z₀ - k x‖ / 2 ≤ ‖z - k x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z₀ z (k x)
      rw [norm_sub_rev] at hz
      linarith
    have hpos : 0 < ‖z₀ - k x‖ := hr.trans_le hfar
    rw [norm_div, norm_neg, norm_pow, norm_div, div_mul_div_comm]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) h1 2)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hfar
      (mul_nonneg (norm_nonneg (g x)) (norm_nonneg (z₀ - k x)))]
  · simpa [hzero] using hasDerivAt_const z (0 : ℂ)
  · have hfar : r ≤ ‖z₀ - k x‖ := le_of_not_gt fun e => hzero (hs x hx e)
    have hne : z - k x ≠ 0 := fun e => by
      have := norm_sub_le_norm_sub_add_norm_sub z₀ z (k x)
      rw [norm_sub_rev] at hz
      rw [e, norm_zero] at this
      linarith
    simpa [div_eq_mul_inv, neg_mul] using
      (((hasDerivAt_id z).sub_const (k x)).inv hne).const_mul (g x)

end KnotContact

end
