/-
Every constant cylinder function on the three-sphere is admissible.
-/
import Canon.Lemmas.GaugeAnalysis.FiniteGroupNondegenerate
import Canon.Lemmas.GaugeAnalysis.SphereRegular
import Canon.Lemmas.GaugeAnalysis.SphereVanishing

/-!
# Admissibility on the three-sphere

A decaying solution of the adjoint equation along a trajectory on the three-sphere has a convex
square mean: the second derivative is twice `‖*d_A z‖²` less the pairing with the curvature, which
is not negative by the inequality of Weitzenböck type.  Tending to zero at both ends it vanishes,
so every trajectory is transversely cut out.

* `GaugeAnalysis.eq_zero_of_convex`: the convexity argument.
* `GaugeAnalysis.eq_zero_of_adjoint_sphere`: the adjoint equation has no decaying solution.
* `GaugeAnalysis.isRegular_of_isFlowLine_sphere`, `GaugeAnalysis.isAdmissible_sphereFamily`.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis

/-- A non-negative function with non-decreasing derivative which tends to zero at both ends
vanishes. -/
theorem eq_zero_of_convex {q p p' : ℝ → ℝ} (hq : ∀ t, 0 ≤ q t)
    (hqd : ∀ t, HasDerivAt q (p t) t) (hpd : ∀ t, HasDerivAt p (p' t) t) (hp' : ∀ t, 0 ≤ p' t)
    (htop : Tendsto q atTop (𝓝 0)) (hbot : Tendsto q atBot (𝓝 0)) (t₀ : ℝ) : q t₀ = 0 := by
  have hmono : Monotone p := monotone_of_deriv_nonneg (fun t => (hpd t).differentiableAt)
    fun t => (hpd t).deriv ▸ hp' t
  refine le_antisymm ?_ (hq t₀)
  have hc : Continuous q := continuous_iff_continuousAt.2 fun t => (hqd t).continuousAt
  rcases le_total 0 (p t₀) with h0 | h0
  · have hm : MonotoneOn q (Ici t₀) := monotoneOn_of_deriv_nonneg (convex_Ici t₀) hc.continuousOn
      (fun t _ => (hqd t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Ici] at ht
        exact (hqd t).deriv ▸ h0.trans (hmono ht.le)
    exact ge_of_tendsto htop ((eventually_ge_atTop t₀).mono fun t ht => hm self_mem_Ici ht ht)
  · have hm : AntitoneOn q (Iic t₀) := antitoneOn_of_deriv_nonpos (convex_Iic t₀) hc.continuousOn
      (fun t _ => (hqd t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Iic] at ht
        exact (hqd t).deriv ▸ (hmono ht.le).trans h0
    exact ge_of_tendsto hbot ((eventually_le_atBot t₀).mono fun t ht => hm ht self_mem_Iic ht)

/-- The linearised gradients of constant cylinder functions vanish. -/
theorem gradientDeriv_sphereFamily (π : sphereFamily.Element) (A b : Form Manifold.RoundThree) :
    sphereFamily.gradientDeriv π A b = 0 := by
  funext a x
  simp [PerturbationFamily.gradientDeriv, gradient_sphereFamily]

variable {π : sphereFamily.Element} {α β : Form Manifold.RoundThree}
  {A : ℝ → Form Manifold.RoundThree}

/-- **The adjoint equation along a trajectory of the three-sphere has no decaying solution.** -/
theorem eq_zero_of_adjoint_sphere (h : IsFlowLine sphereFamily π α β A)
    {c : smoothPaths Manifold.RoundThree}
    (hc : (c : PairPath Manifold.RoundThree) ∈ InstantonFloer.Closed.sections sphereModel)
    (hc1 : ∀ t, ((c : PairPath Manifold.RoundThree) t).1 = 0)
    (hcd : ∀ t, covAdjoint sphereModel (A t) ((c : PairPath Manifold.RoundThree) t).2 = 0)
    (hcv : ∀ t i x, formVelocity (fun s => ((c : PairPath Manifold.RoundThree) s).2) t i x =
      -(starCovCurl sphereModel (A t) ((c : PairPath Manifold.RoundThree) t).2 i x +
        sphereFamily.gradientDeriv π (A t) ((c : PairPath Manifold.RoundThree) t).2 i x))
    (t : ℝ) : smoothField sphereModel c t = 0 := by
  set z : ℝ → Form Manifold.RoundThree :=
    fun s => ((c : PairPath Manifold.RoundThree) s).2 with hz_def
  have hz : IsSmoothPath z := c.2.1.2
  have hz' := isSmoothPath_formVelocity hz
  have hzc : ∀ s, IsConnection (z s) := fun s =>
    (isSmoothPair_slice c.2 s).2.2
  have hA : IsSmoothPath A := h.2.1
  have hvA : ∀ s a x, formVelocity A s a x = starCurvature sphereModel (A s) a x := fun s a x => by
    rw [show formVelocity A s a x = deriv (fun r => A r a x) s from rfl, h.2.2.1 s a x]
    simp [vectorField, gradient_sphereFamily]
  have hv : ∀ s a x, formVelocity z s a x = -starCovCurl sphereModel (A s) (z s) a x :=
    fun s a x => by rw [hcv, gradientDeriv_sphereFamily]; simp [hz_def]
  have hv2 : ∀ s a x, formVelocity (formVelocity z) s a x =
      -(starCovCurl sphereModel (A s) (formVelocity z s) a x +
        (⁅starCurvature sphereModel (A s) (a + 1) x, z s (a + 2) x⁆ -
          ⁅starCurvature sphereModel (A s) (a + 2) x, z s (a + 1) x⁆)) := fun s a x => by
    have h1 := ((hasDerivAt_starCovCurl (e := sphereModel) hA hz s a x).neg).congr_of_eventuallyEq
      (f₁ := fun r => formVelocity z r a x) (.of_forall fun r => hv r a x)
    rw [hvA, hvA] at h1
    exact h1.deriv
  set q : ℝ → ℝ := fun s => l2Inner sphereModel (z s) (z s) with hq_def
  set p : ℝ → ℝ := fun s => l2Inner sphereModel (z s) (formVelocity z s)
  have hqd : ∀ s, HasDerivAt q (2 * p s) s := fun s =>
    (hasDerivAt_l2Inner sphereModel hz hz s).congr_deriv (by
      rw [two_mul, show l2Inner sphereModel (formVelocity z s) (z s) =
        l2Inner sphereModel (z s) (formVelocity z s) by simp [l2Inner, real_inner_comm]])
  have hzc' : ∀ s, IsConnection (formVelocity z s) := isConnection_formVelocity hz hzc
  have hpd : ∀ s, HasDerivAt p
      (2 * l2Inner sphereModel (starCovCurl sphereModel (A s) (z s))
          (starCovCurl sphereModel (A s) (z s)) -
        ∫ x, curvaturePairing (A s) (z s) x ∂Manifold.frameVolume sphereModel.toFun) s := fun s => by
    refine (hasDerivAt_l2Inner sphereModel hz hz' s).congr_deriv ?_
    have hvs : formVelocity z s = -starCovCurl sphereModel (A s) (z s) :=
      funext fun a => funext fun x => hv s a x
    have hsym := l2Inner_starCovCurl_comm (e := sphereModel) (h.1 s) (hzc s) (hzc' s)
    have hw : formVelocity (formVelocity z) s =
        -starCovCurl sphereModel (A s) (formVelocity z s) - fun a x =>
          ⁅starCurvature sphereModel (A s) (a + 1) x, z s (a + 2) x⁆ -
            ⁅starCurvature sphereModel (A s) (a + 2) x, z s (a + 1) x⁆ :=
      funext fun a => funext fun x => by rw [hv2]; simp only [Pi.sub_apply, Pi.neg_apply]; abel
    rw [hw, hvs]
    rw [hvs] at hsym
    have hI := integrable_inner_forms (e := sphereModel) (fun a => (hzc s a).1.continuous)
      (continuous_starCovCurl_sphereModel (h.1 s) (hvs ▸ hzc' s))
    have hsub := integral_sub hI.neg (integrable_curvaturePairing (h.1 s) (hzc s))
    simp only [l2Inner, curvaturePairing, Pi.neg_apply, Pi.sub_apply, inner_neg_left,
      inner_neg_right, inner_sub_right, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      integral_neg, neg_neg] at hsub hsym ⊢
    linarith
  have hp' : ∀ s, 0 ≤ 2 * l2Inner sphereModel (starCovCurl sphereModel (A s) (z s))
      (starCovCurl sphereModel (A s) (z s)) -
        ∫ x, curvaturePairing (A s) (z s) x ∂Manifold.frameVolume sphereModel.toFun := fun s =>
    sub_nonneg.2 (integral_sum_lie_starCurvature_le (h.1 s) (hzc s) (hcd s))
  have hqn : ∀ s, q s = ‖(smoothField sphereModel c s :
      Completion (PairFields sphereModel))‖ ^ 2 := fun s => by
    rw [Completion.norm_coe, ← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner,
      toPair_smoothField]
    exact (integral_pairInner_zero_fst (hc1 s)).symm
  obtain ⟨δ, hδ, hbd⟩ := mem_sections_iff.1 hc
  obtain ⟨-, ⟨Cm, hCm⟩, Cp, hCp⟩ :=
    mem_weightedBounded_weightExponent_iff.1 (coe_smoothField_mem_weightedBounded (h.1 0) hbd)
  have hlim : ∀ {l : Filter ℝ} {C : ℝ}, Tendsto (fun s : ℝ => |s|) l atTop →
      (∀ᶠ s in l, ‖(smoothField sphereModel c s : Completion (PairFields sphereModel))‖ ≤
        C * Real.exp (-δ * |s|)) → Tendsto q l (𝓝 0) := fun {l C} hl hle => by
    have he : Tendsto (fun s => (C * Real.exp (-δ * |s|)) ^ 2) l (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).pow 2
    exact squeeze_zero' (.of_forall fun s => (hqn s).symm ▸ sq_nonneg _)
      (hle.mono fun s hs => (hqn s).symm ▸ pow_le_pow_left₀ (norm_nonneg _) hs 2) he
  have h0 := eq_zero_of_convex (fun s => (hqn s).symm ▸ sq_nonneg _) hqd
    (fun s => (hpd s).const_mul 2) (fun s => mul_nonneg zero_le_two (hp' s))
    (hlim tendsto_abs_atTop_atTop ((eventually_ge_atTop 0).mono fun s hs => by
      simpa [abs_of_nonneg hs] using hCp s hs))
    (hlim tendsto_abs_atBot_atTop ((eventually_le_atBot 0).mono fun s hs => by
      simpa [abs_of_nonpos hs] using hCm s hs)) t
  rw [hqn, Completion.norm_coe] at h0
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-- **Every trajectory of the three-sphere is transversely cut out.** -/
theorem isRegular_of_isFlowLine_sphere (hα : α ∈ criticalSet sphereFamily π)
    (hβ : β ∈ criticalSet sphereFamily π) (h : IsFlowLine sphereFamily π α β A) :
    IsRegular sphereFamily π A := by
  have : ConnectedSpace Manifold.RoundThree := isIntegralHomologySphere_unitSphere.2.2.2.2.1
  have : SimplyConnectedSpace Manifold.RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hnd : ∀ {B}, B ∈ criticalSet sphereFamily π → IsNondegenerate sphereFamily π B := fun hB =>
    isNondegenerate_loopFreeFamily_of_finite (x₀ := Classical.arbitrary Manifold.RoundThree) hB
  obtain ⟨μ, hμ, hinjα⟩ := exists_shift_injective hα.1 (hnd hα)
  obtain ⟨ν, hν, hinjβ⟩ := exists_shift_injective hβ.1 (hnd hβ)
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r < min (μ / 2) (ν / 2) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm sphereFamily π hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1) hd
    (fun j => isBddSmooth_const (0 : ℝ) j)
  have hm := hinjα (2 * r) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  have hp := hinjβ (-2 * r) (by simp [hr.ne']) (by rw [abs_of_neg (by linarith)]; linarith)
  exact (isRegular_iff_forall_exists_isWeak h hα.1 hβ.1 hB (exists_rate_tanh r) (hnd hα) (hnd hβ)
    (exists_damping_tanh hr.le) hm hp).2 fun f =>
      exists_isWeak_of_adjoint_eq_zero h hα.1 hβ.1 hB (exists_rate_tanh r) (hnd hα) (hnd hβ)
        (exists_damping_tanh hr.le) hm hp
        (fun c hc hc1 hcd hcv _ => eq_zero_of_adjoint_sphere h hc hc1 hcd hcv) f

/-- **Every constant cylinder function on the three-sphere is admissible.** -/
theorem isAdmissible_sphereFamily (π : sphereFamily.Element) : IsAdmissible sphereFamily π := by
  have : ConnectedSpace Manifold.RoundThree := isIntegralHomologySphere_unitSphere.2.2.2.2.1
  have : SimplyConnectedSpace Manifold.RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨isSmall_sphereFamily π, fun _ hA => isNondegenerate_loopFreeFamily_of_finite
    (x₀ := Classical.arbitrary Manifold.RoundThree) hA,
    fun _ hα _ hβ _ h => isRegular_of_isFlowLine_sphere hα hβ h⟩

end GaugeAnalysis

end
