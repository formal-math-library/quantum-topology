/-
The relator polygon winds an integral number of times round the surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Area
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Degree
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The degree of the relator polygon is an integer

The sum over the cones of the relator polygon of an invariant density is a fixed multiple of its
integral over the surface.  For the sum of the translates of a density concentrated near a point
with an orbit off the edges, the factor is a sum of winding numbers.

## Main results

* `FurtherTheory.Faithful.exists_int_sum_cone_eq`: the factor is an integer.
-/

open Complex Set MeasureTheory Filter Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The exponential of the integral of the logarithmic derivative of a path. -/
theorem exp_integral_div_sub {e e' : ℝ → ℂ} (he : IsEdge e e') {ζ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, e t ≠ ζ) :
    exp (∫ t in (0 : ℝ)..1, e' t / (e t - ζ)) = (e 1 - ζ) / (e 0 - ζ) := by
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  set r : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t with hr
  have hrm : ∀ t, r t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hrt : ∀ t ∈ Icc (0 : ℝ) 1, r t = t := fun t ht => by simp [hr, projIcc_of_mem _ ht]
  have hrc : Continuous r := continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))
  have hg : Continuous fun t => e' (r t) / (e (r t) - ζ) :=
    (he.continuous_deriv.comp hrc).div ((hec.comp hrc).sub continuous_const) fun t =>
      sub_ne_zero.2 (h _ (hrm t))
  have hH : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, e' (r s) / (e (r s) - ζ))
      (e' (r t) / (e (r t) - ζ)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hG : ∀ t, HasDerivAt
      (fun t => (e t - ζ) * exp (-∫ s in (0 : ℝ)..t, e' (r s) / (e (r s) - ζ)))
      (e' t * exp (-∫ s in (0 : ℝ)..t, e' (r s) / (e (r s) - ζ)) +
        (e t - ζ) * (exp (-∫ s in (0 : ℝ)..t, e' (r s) / (e (r s) - ζ)) *
          -(e' (r t) / (e (r t) - ζ)))) t := fun t =>
    ((he.hasDerivAt t).sub_const ζ).mul (hH t).neg.cexp
  have h1 := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (continuous_iff_continuousAt.2 fun t => (hG t).continuousAt).continuousOn (fun t ht => by
      refine ((hG t).congr_deriv ?_).hasDerivWithinAt
      have := sub_ne_zero.2 (h t (Ico_subset_Icc_self ht))
      rw [hrt t (Ico_subset_Icc_self ht)]
      field_simp
      ring) 1 (right_mem_Icc.2 zero_le_one)
  rw [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one, exp_neg,
    intervalIntegral.integral_congr (g := fun t => e' t / (e t - ζ)) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hrt t ht]] at h1
  rw [eq_div_iff (sub_ne_zero.2 (h 0 (left_mem_Icc.2 zero_le_one))), ← h1]
  field_simp [exp_ne_zero]

/-- A smooth path has measure zero. -/
theorem volume_image_edge {e e' : ℝ → ℂ} (he : IsEdge e e') (s : Set ℝ) :
    volume (e '' s) = 0 := by
  have hd : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => e z.re)
      ((ContinuousLinearMap.toSpanSingleton ℝ (e' z.re)).comp reCLM) z := fun z =>
    (he.hasDerivAt z.re).hasFDerivAt.comp z reCLM.hasFDerivAt
  refine measure_mono_null (t := (fun z : ℂ => e z.re) '' univ) ?_
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z _ => (hd z).hasFDerivWithinAt) fun z _ => ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨t, mem_univ _, by simp⟩
  · by_contra hne
    have := (LinearMap.equivOfDetNeZero _ hne).injective (a₁ := I) (a₂ := 0) (by simp)
    exact I_ne_zero this

/-- The pole at a point, made smooth in a disc, and the integral of its `∂̄`. -/
theorem exists_smoothPole (ζ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℂ → ℂ, ContDiff ℝ ∞ k ∧ (∀ w, r ≤ dist w ζ → k w = (w - ζ)⁻¹) ∧
      tsupport (dzbar k) ⊆ Metric.closedBall ζ r ∧ ∫ z, dzbar k z = Real.pi := by
  let ρ : ContDiffBump ζ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set c : ℂ → ℂ := fun w => (ρ w : ℂ) with hc
  have hcd : ContDiff ℝ ∞ c := ofRealCLM.contDiff.comp ρ.contDiff
  set k : ℂ → ℂ := fun w => (1 - c w) * (w - ζ)⁻¹ with hk
  have hkζ : k =ᶠ[𝓝 ζ] fun _ => 0 := by
    filter_upwards [ρ.eventuallyEq_one] with w hw
    simp [hk, hc, hw]
  have hinv : ∀ {w}, w ≠ ζ → DifferentiableAt ℂ (fun w : ℂ => (w - ζ)⁻¹) w := fun hw =>
    (differentiableAt_id.sub_const ζ).inv (sub_ne_zero.2 hw)
  have hfar : ∀ w, r ≤ dist w ζ → k w = (w - ζ)⁻¹ := fun w hw => by
    simp only [hk, hc, ρ.zero_of_le_dist hw, ofReal_zero, sub_zero, one_mul]
  have hd : ∀ w, dzbar k w = -(wirtingerBar c w / (w - ζ)) := fun w => by
    rcases eq_or_ne w ζ with rfl | hw
    · rw [(dz_congr hkζ).2]
      simp [dzbar]
    · rw [dzbar_eq_wirtingerBar, hk, (wirtinger_mul (f := fun w => 1 - c w)
        ((hcd.differentiable (by simp) w).const_sub 1) ((hinv hw).restrictScalars ℝ)).2,
        (wirtinger_of_differentiableAt (hinv hw)).2]
      simp only [wirtingerBar, fderiv_const_sub, _root_.neg_apply]
      ring
  refine ⟨k, contDiff_iff_contDiffAt.2 fun w => ?_, hfar,
    closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall, ?_⟩
  · rcases eq_or_ne w ζ with rfl | hw
    · exact contDiffAt_const.congr_of_eventuallyEq hkζ
    · exact (contDiffAt_const.sub hcd.contDiffAt).mul
        ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hw))
  · by_contra hn
    rw [Metric.mem_closedBall, not_le] at hn
    refine hw ?_
    have e : k =ᶠ[𝓝 w] fun w => (w - ζ)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist continuous_const)).mem_nhds hn] with v hv using hfar v (le_of_lt hv)
    rw [(dz_congr e).2, dzbar_eq_wirtingerBar, (wirtinger_of_differentiableAt
      (hinv (dist_pos.1 (hr.trans hn)))).2]
  · have h1 := integral_wirtingerBar_div (φ := fun t => c (ζ + t))
      ((hcd.comp (contDiff_const.add contDiff_id)).of_le (by norm_num))
      ((ρ.hasCompactSupport.comp_left (g := ofReal) ofReal_zero).comp_homeomorph
        (Homeomorph.addLeft ζ))
    simp only [hd]
    rw [integral_neg, ← integral_add_left_eq_self _ ζ, neg_eq_iff_eq_neg,
      ← mul_one (-(Real.pi : ℂ))]
    convert h1 using 1
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [add_sub_cancel_left, wirtingerBar]
      rw [fderiv_comp_add_left]
    · simp [hc, ρ.eventuallyEq_one.eq_of_nhds]

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The sum of the translates of a density with compact support is smooth and invariant, and its
integral over the surface is that of the density. -/
theorem IsCutoff.densitySum_spec (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {q : ℂ → ℂ}
    (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q) (hqU : tsupport q ⊆ upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (fun z => ∑ᶠ γ, movedDensity (ι γ) q z) upperHalfPlaneSet ∧
      (∀ δ, ∀ z ∈ upperHalfPlaneSet, movedDensity (ι δ)
        (fun z => ∑ᶠ γ, movedDensity (ι γ) q z) z = ∑ᶠ γ, movedDensity (ι γ) q z) ∧
      ∫ z, (χ z : ℂ) * ∑ᶠ γ, movedDensity (ι γ) q z = ∫ z, q z := by
  refine ⟨ContDiffOn.congr (f := periodize ι fun γ w => ((‖invDeriv (ι γ) w‖ ^ 2 : ℝ) : ℂ) * q w)
    (h.contDiffOn_periodize hqc.isCompact hqU (by norm_num) (fun γ => ?_)
      fun γ => tsupport_mul_subset_right) fun z hz => finsum_congr fun γ => by
        simp only [movedDensity, invDeriv_moebius _ hz], fun δ z hz => ?_, ?_⟩
  · refine (ofRealCLM.contDiff.comp (ContDiff.norm_sq ℝ ?_)).mul hq
    unfold invDeriv
    fun_prop
  · rw [movedDensity, mul_finsum, ← finsum_comp_equiv (Equiv.mulRight δ)
      (f := fun γ => movedDensity (ι γ) q z)]
    refine finsum_congr fun γ => ?_
    simp only [movedDensity, Equiv.coe_mulRight, map_mul, moebius_mul _ _ hz,
      deriv_moebius_mul _ _ hz, norm_mul]
    push_cast
    ring
  · rw [← h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport
      hχ.tsupport_subset hχ.periodize_eq hq.continuous hqc hqU]
    simp only [movedDensity, Complex.real_smul]

/-- There is a disc that no translate of finitely many edges meets. -/
theorem exists_closedBall_disjoint {κ : Type*} [Finite κ] (h : IsProperCocompact ι)
    {e e' : κ → ℝ → ℂ} (he : ∀ l, IsEdge (e l) (e' l)) :
    ∃ (ζ : ℂ) (r : ℝ), 0 < r ∧ Metric.closedBall ζ r ⊆ upperHalfPlaneSet ∧
      ∀ γ l, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (ι γ) (e l t)) ζ := by
  have hL : Metric.closedBall (2 * I) 1 ⊆ upperHalfPlaneSet := fun z hz => by
    have h1 := (abs_im_le_norm (z - 2 * I)).trans (mem_closedBall_iff_norm.1 hz)
    have h2 : |z.im - 2| ≤ 1 := by simpa using h1
    exact show 0 < z.im by linarith [(abs_le.1 h2).1]
  have hc : ∀ {f f' : ℝ → ℂ}, IsEdge f f' → Continuous f := fun hf =>
    continuous_iff_continuousAt.2 fun t => (hf.hasDerivAt t).continuousAt
  obtain ⟨S, hS⟩ := h.exists_finset (K := ⋃ l, e l '' Icc 0 1)
    (isCompact_iUnion fun l => isCompact_Icc.image (hc (he l)))
    (iUnion_subset fun l => image_subset_iff.2 fun t _ => (he l).mem t)
    (isCompact_closedBall (2 * I) 1) hL
  set X : Set ℂ := ⋃ γ ∈ S, ⋃ l, movedPath (ι γ) (e l) '' Icc 0 1 with hX
  have hXc : IsCompact X := S.isCompact_biUnion fun γ _ => isCompact_iUnion fun l =>
    isCompact_Icc.image (hc ((he l).moved (ι γ)))
  have hX0 : volume X = 0 := (measure_biUnion_null_iff S.countable_toSet).2 fun γ _ =>
    measure_iUnion_null fun l => volume_image_edge ((he l).moved (ι γ)) _
  obtain ⟨ζ, hζ, hζX⟩ : ∃ ζ ∈ Metric.ball (2 * I) (1 : ℝ), ζ ∉ X := by
    by_contra! hall
    exact (Metric.measure_ball_pos volume (2 * I) one_pos).ne' (measure_mono_null hall hX0)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (Metric.isOpen_ball.mem_nhds hζ) (hXc.isClosed.isOpen_compl.mem_nhds hζX))
  refine ⟨ζ, r, hr, fun z hz => hL (Metric.ball_subset_closedBall (hsub hz).1),
    fun γ l t ht => lt_of_not_ge fun hle => ?_⟩
  have hz := hsub (Metric.mem_closedBall.2 hle)
  exact hz.2 (mem_biUnion (hS _ (mem_iUnion.2 ⟨l, t, ht, rfl⟩) γ
    (Metric.ball_subset_closedBall hz.1)) (mem_iUnion.2 ⟨l, t, ht, rfl⟩))

/-- The `∂̄` of a form of type `(1, 0)` moved by a transformation. -/
theorem dzbar_deriv_mul_comp (a : SL(2, ℝ)) {k : ℂ → ℂ} (hk : Differentiable ℝ k) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    dzbar (fun w => deriv (moebius a) w * k (moebius a w)) z = movedDensity a (dzbar k) z := by
  have h1 : DifferentiableAt ℂ (deriv (moebius a)) z :=
    (((differentiableOn_halfPlane_moebius a).analyticOnNhd isOpen_upperHalfPlaneSet).deriv z
      hz).differentiableAt
  have h2 := differentiableAt_moebius a hz
  rw [dzbar_eq_wirtingerBar, show (fun w => deriv (moebius a) w * k (moebius a w)) =
    fun w => deriv (moebius a) w * (k ∘ moebius a) w from rfl, (wirtinger_mul (h1.restrictScalars ℝ)
    ((hk _).comp z (h2.restrictScalars ℝ))).2, (wirtinger_of_differentiableAt h1).2,
    (wirtinger_comp_holomorphic (hk _) h2).2, movedDensity, ← dzbar_eq_wirtingerBar,
    ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
  ring

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {j : RelatorGroup g →* SL(2, ℝ)}

/-- **The winding number** of a translate of the relator polygon. -/
theorem exists_int_sum_cone_moved (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x)
    {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hkr : ∀ w, r ≤ dist w ζ → k w = (w - ζ)⁻¹) (a : SL(2, ℝ))
    (hfar : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius a (relatorEdge h j l t)) ζ) :
    ∃ N : ℤ, ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l)
      (movedDensity a (dzbar k)) = Real.pi * N := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  set q : ℂ → ℂ := fun w => deriv (moebius a) w * k (moebius a w) with hq
  have hqd : ContDiffOn ℝ 1 q upperHalfPlaneSet :=
    ((((differentiableOn_halfPlane_moebius a).deriv isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ).mul
      (hk1.comp_contDiffOn ((contDiffOn_moebius a).of_le (by norm_num)))
  have hne : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, moebius a (relatorEdge h j l t) ≠ ζ := fun l t ht =>
    dist_pos.1 (hr.trans (hfar l t ht))
  have hstokes : 2 * I * ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l)
      (movedDensity a (dzbar k)) =
      ∑ l, edgeIntegral q (relatorEdge h j l) (relatorEdgeDeriv h j l) := by
    rw [Finset.mul_sum, ← add_zero (∑ l, edgeIntegral q _ _),
      ← sum_relatorCorner_sub (ι := j) (rayIntegral I q), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have he := isEdge_relatorEdge h j l
    rw [← coneIntegral_congr fun z hz => dzbar_deriv_mul_comp a
      (hk1.differentiable one_ne_zero) (he.coneSet_subset hI hz), he.cone_stokes hI hqd,
      (relatorEdge_ends hj l).1, (relatorEdge_ends hj l).2, add_sub]
  have hexp : ∀ l, exp (edgeIntegral q (relatorEdge h j l) (relatorEdgeDeriv h j l)) =
      (moebius a (relatorCorner j (l + 1)) - ζ) / (moebius a (relatorCorner j l) - ζ) := fun l => by
    rw [← (relatorEdge_ends hj l).1, ← (relatorEdge_ends hj l).2]
    refine Eq.trans (congrArg exp (intervalIntegral.integral_congr fun t ht => ?_))
      (exp_integral_div_sub ((isEdge_relatorEdge h j l).moved a) (hne l))
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hq, hkr _ (hfar l t ht).le, movedPath, movedPathDeriv]
    ring
  -- the product of the quotients telescopes
  let R : ℂ → Additive ℂˣ := fun w =>
    if hw : moebius a w - ζ = 0 then 0 else Additive.ofMul (Units.mk0 _ hw)
  have hR : ∀ w, moebius a w - ζ ≠ 0 → ((R w).toMul : ℂ) = moebius a w - ζ := fun w hw => by
    simp [R, hw]
  have hprod : exp (2 * I * ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l)
      (movedDensity a (dzbar k))) = 1 := by
    rw [hstokes, exp_sum, ← inv_eq_one, ← Finset.prod_inv_distrib,
      ← Units.val_one, ← toMul_zero, ← sum_relatorCorner_sub (g := g) (ι := j) R, toMul_sum,
      Units.coe_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    have h0 := sub_ne_zero.2 (hne l 0 (left_mem_Icc.2 zero_le_one))
    have h1 := sub_ne_zero.2 (hne l 1 (right_mem_Icc.2 zero_le_one))
    rw [(relatorEdge_ends hj l).1] at h0
    rw [(relatorEdge_ends hj l).2] at h1
    rw [hexp, inv_div, toMul_sub, Units.val_div_eq_div_val, hR _ h0, hR _ h1]
  obtain ⟨N, hN⟩ := exp_eq_one_iff.1 hprod
  exact ⟨N, mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (by rw [hN]; ring)⟩

/-- **The degree of the relator polygon is an integer**: the sums over its cones of invariant
densities are an integral multiple of the integrals over the surface. -/
theorem exists_int_sum_cone_eq (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x)
    (hp : IsProperCocompact j) (hχ : IsCutoff j χ) :
    ∃ N : ℤ, ∀ η : ℂ → ℂ, ContDiffOn ℝ 1 η upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (j γ) η z = η z) →
      ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l) η =
        N * ∫ z, (χ z : ℂ) * η z := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have he := fun l => isEdge_relatorEdge h j l
  obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hp he
  obtain ⟨k, hk, hkr, hks, hki⟩ := exists_smoothPole ζ hr
  have hkd : ContDiff ℝ 1 (dzbar k) := by
    have := (contDiffOn_wirtinger isOpen_univ hk.contDiffOn).2
    rw [← dzbar_eq_wirtingerBar] at this
    exact (contDiffOn_univ.1 this).of_le (by norm_num)
  have hkc : HasCompactSupport (dzbar k) :=
    (isCompact_closedBall ζ r).of_isClosed_subset (isClosed_tsupport _) hks
  obtain ⟨h1, h2, h3⟩ := hχ.densitySum_spec hp hkd hkc (hks.trans hball)
  obtain ⟨S, hS⟩ := hp.exists_finset
    (isCompact_iUnion fun l => (he l).isCompact_coneSet (b := I))
    (iUnion_subset fun l => (he l).coneSet_subset hI) (isCompact_closedBall ζ r) hball
  choose N hN using fun γ => exists_int_sum_cone_moved hj hk hr hkr (j γ) (hfar γ)
  refine ⟨∑ γ ∈ S, N γ, fun η hη hi => ?_⟩
  have hcone : ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l)
      (fun z => ∑ᶠ γ, movedDensity (j γ) (dzbar k) z) = Real.pi * ∑ γ ∈ S, (N γ : ℂ) := by
    rw [← coneFunctional_eq he hI (fun l z hz => hS z (mem_iUnion.2 ⟨l, hz⟩)) hkd.continuous hks,
      coneFunctional, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => hN γ
  have key := hp.cone_mul_integral_eq he hI (fun q _ hq => sum_relatorEdge_closed hj hq)
    hχ.contDiff hχ.hasCompactSupport hχ.tsupport_subset hχ.periodize_eq hη h1 hi h2
  rw [h3, hki, hcone] at key
  refine mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (key.trans ?_)
  push_cast
  ring

end FurtherTheory.Faithful
