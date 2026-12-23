/-
Harmonic functions with a simple pole on a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Energy
import Canon.Lemmas.FurtherTheory.RiemannRelations.DualForm
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Harmonic functions with a simple pole

At every point of a compact Riemann surface there is a function with a given simple pole whose `∂̄`
is minus the conjugate of a holomorphic form, and which is harmonic off the point.  It is a pole cut
off in a disc of a chart plus a smooth function, whose energy is bounded when the point moves in a
smaller disc.

## Main definitions

* `IsPolarFunction e c r k z₀ u F τ ψ`: the function is `u + F`.

## Main results

* `exists_isPolarFunction`: these functions exist, of bounded energy.
* `exists_isPolarFunction_of_mem_nhds`: they exist with the pole cut off near a point.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface CurveField.Complex MeasureTheory
  Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

/-- **Cut-off poles in the plane.** The pole `-k / (z - z₀)` at a point of the disc of radius `r` is
cut off between the radii `2 r` and `3 r`; its `∂̄` is a test function which represents the value at
`z₀` of holomorphic functions and is bounded in energy. -/
theorem exists_cutoff_pole (c : ℂ) {r : ℝ} (hr : 0 < r) (k : ℂ) :
    ∃ M : ℝ, ∀ z₀ ∈ ball c r, ∃ q φ : ℂ → ℂ, tsupport q ⊆ closedBall c (3 * r) ∧
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ closedBall c (3 * r) ∧
      (∀ z ≠ z₀, DifferentiableAt ℝ q z ∧ wirtingerBar q z = φ z) ∧
      (∀ z ∈ ball c (2 * r), q z = -k / (z - z₀) ∧ φ z = 0) ∧
      (∀ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball c (5 * r)) → ∫ z, φ z * θ z = π * k * θ z₀) ∧
      ∫ z, normSq (φ z) ≤ M := by
  let β : ContDiffBump c := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  set χ : ℂ → ℂ := fun z => (β z : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχ1 : ∀ z ∈ ball c (2 * r), χ =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hw)]
  have hχs : tsupport χ ⊆ closedBall c (3 * r) := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [← β.tsupport_eq]
    exact subset_tsupport _ fun h => hw (by simp [χ, h])
  have hφ0 : ∀ z ∈ ball c (2 * r), wirtingerBar χ z = 0 := fun z hz => by
    rw [(wirtinger_congr (hχ1 z hz)).2,
      (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
  have hφs : tsupport (wirtingerBar χ) ⊆ closedBall c (3 * r) :=
    closure_minimal (fun w hw => by_contra fun h =>
      hw (wirtinger_of_notMem_tsupport fun h' => h (hχs h')).2) isClosed_closedBall
  refine ⟨∫ z, normSq (wirtingerBar χ z) * (normSq k / r ^ 2), fun z₀ hz₀ => ?_⟩
  have hsub : ball z₀ r ⊆ ball c (2 * r) := fun z hz => by
    rw [mem_ball] at hz hz₀ ⊢
    linarith [dist_triangle z z₀ c]
  set P : ℂ → ℂ := fun z => -k / (z - z₀)
  have hP : ∀ z ≠ z₀, AnalyticAt ℂ P z := fun z hz =>
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hz)
  refine ⟨fun z => χ z * P z, fun z => wirtingerBar χ z * P z, tsupport_mul_subset_left.trans hχs,
    contDiff_iff_contDiffAt.2 fun z => ?_, tsupport_mul_subset_left.trans hφs, fun z hz => ?_,
    fun z hz => ?_, fun θ hθ => ?_, ?_⟩
  · by_cases hz : z = z₀
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      rw [hz]
      filter_upwards [ball_mem_nhds z₀ hr] with w hw
      rw [hφ0 w (hsub hw), zero_mul]
    · exact (contDiff_wirtinger hχ).2.contDiffAt.mul
        (((hP z hz).contDiffAt (n := ∞)).restrict_scalars ℝ)
  · have h1 := (hP z hz).differentiableAt
    have h2 : DifferentiableAt ℝ χ z := hχ.differentiable (by simp) z
    refine ⟨h2.mul (h1.restrictScalars ℝ), ?_⟩
    rw [(wirtinger_mul h2 (h1.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt h1).2,
      mul_zero, add_zero]
  · beta_reduce
    rw [hφ0 z hz, zero_mul, (hχ1 z hz).self_of_nhds, one_mul]
    exact ⟨rfl, rfl⟩
  · have hball : ball z₀ (4 * r) ⊆ ball c (5 * r) := fun z hz => by
      rw [mem_ball] at hz hz₀ ⊢
      linarith [dist_triangle z z₀ c]
    have h1 := integral_wirtingerBar_mul_of_punctured (χ := χ) (g := fun z => P z * θ z)
      (c := z₀) (r := r / 2) (R := 4 * r) (by positivity) (hχ.of_le (by simp))
      (hχs.trans fun z hz => by
        rw [mem_closedBall] at hz
        rw [mem_ball] at hz₀ ⊢
        linarith [dist_triangle z c z₀, dist_comm z₀ c])
      (fun z hz => hχ1 z (hsub (closedBall_subset_ball (by linarith) hz)))
      fun z hz => ((hP z hz.2).differentiableAt.mul (hθ.differentiableAt
        (isOpen_ball.mem_nhds (hball hz.1)))).differentiableWithinAt
    have h2 := (hθ.mono ((closedBall_subset_ball
      (by linarith : r / 2 < 4 * r)).trans hball)).circleIntegral_sub_inv_smul (w := z₀)
      (mem_ball_self (by positivity))
    have h3 : (∮ z in C(z₀, r / 2), P z * θ z) = -k * ((2 * π * I : ℂ) • θ z₀) := by
      rw [← h2, ← smul_eq_mul (-k), ← circleIntegral.integral_smul]
      congr 1
      funext z
      simp only [P, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [h3] at h1
    simp only [mul_assoc]
    refine mul_left_cancel₀ (by simp : (2 * I : ℂ) ≠ 0) (h1.trans ?_)
    rw [smul_eq_mul]
    ring
  · have hw : Continuous (wirtingerBar χ) := (contDiff_wirtinger hχ).2.continuous
    have hc : HasCompactSupport (wirtingerBar χ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hφs
    refine integral_mono_of_nonneg (ae_of_all _ fun z => normSq_nonneg _) ?_
      (ae_of_all _ fun z => ?_)
    · exact ((continuous_normSq.comp hw).mul continuous_const).integrable_of_hasCompactSupport
        (hc.comp_left (g := normSq) (map_zero _)).mul_right
    · beta_reduce
      by_cases hz : z ∈ ball c (2 * r)
      · rw [hφ0 z hz]
        simp
      · rw [normSq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
        rw [normSq_div, normSq_neg]
        refine div_le_div_of_nonneg_left (normSq_nonneg _) (by positivity) ?_
        rw [normSq_eq_norm_sq]
        refine pow_le_pow_left₀ hr.le ?_ 2
        rw [mem_ball, not_lt] at hz
        rw [mem_ball] at hz₀
        rw [← dist_eq_norm]
        linarith [dist_triangle z z₀ c]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- An energy is not negative. -/
theorem formEnergy_nonneg (τ : atlas ℂ X → ℂ → ℂ) : 0 ≤ formEnergy τ := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  choose t ht0 ht using C.nonneg
  rw [formEnergy, hC, Cutoffs.integral, re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [ht, ← ofReal_mul, integral_complex_ofReal, ofReal_re]
  exact integral_nonneg fun z => mul_nonneg (ht0 _ _) (normSq_nonneg _)

/-- The function `u + F` is harmonic off the point `z₀` of the chart `e` and has there the pole
`-k / (z - z₀)`: the function `F` is smooth and `u` is the pole, cut off between the radii `2 r` and
`3 r` about `c`.  The forms `τ` and `-ψ̄` are the `∂̄` of `u` and of `u + F`. -/
structure IsPolarFunction (e : atlas ℂ X) (c : ℂ) (r : ℝ) (k z₀ : ℂ) (u F : X → ℂ)
    (τ ψ : atlas ℂ X → ℂ → ℂ) : Prop where
  /-- The disc. -/
  ball_subset : ball c (5 * r) ⊆ e.1.target
  /-- The pole lies in the inner part. -/
  mem_ball : z₀ ∈ ball c r
  /-- The function `F` is smooth. -/
  smooth : IsSmoothFunction F
  /-- The form `τ` is smooth. -/
  mem_zeroOneForms : τ ∈ zeroOneForms X
  /-- The form `ψ` is holomorphic. -/
  mem_holomorphicOneForms : ψ ∈ holomorphicOneForms X
  /-- The pole is cut off. -/
  eq_zero : ∀ x ∉ e.1.symm '' closedBall c (3 * r), u x = 0
  /-- The pole. -/
  eq_pole : ∀ z ∈ ball c (2 * r), u (e.1.symm z) = -k / (z - z₀)
  /-- Off the larger disc `u` is holomorphic. -/
  form_eq_zero : ∀ e' : atlas ℂ X, ∀ z ∈ e'.1.target,
    e'.1.symm z ∉ e.1.symm '' closedBall c (3 * r) → τ e' z = 0
  /-- On the smaller disc `u` is holomorphic. -/
  form_eq_zero_of_mem : ∀ z ∈ ball c (2 * r), τ e z = 0
  /-- The form `τ` is the `∂̄` of `u`. -/
  wirtingerBar_eq : ∀ e' : atlas ℂ X, ∀ z ∈ e'.1.target, e'.1.symm z ≠ e.1.symm z₀ →
    DifferentiableAt ℝ (u ∘ e'.1.symm) z ∧ wirtingerBar (u ∘ e'.1.symm) z = τ e' z
  /-- The form `-ψ̄` is the `∂̄` of `u + F`. -/
  dbar_eq : dbar F = -(τ + fun e z => conj (ψ e z))
  /-- The form `τ` represents the evaluation at the pole. -/
  formPairing_eq : ∀ θ : atlas ℂ X → ℂ → ℂ, (∀ e : atlas ℂ X, ContinuousOn (θ e) e.1.target) →
    (∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) →
    DifferentiableOn ℂ (θ e) (ball c (5 * r)) → formPairing τ θ = π * k * θ e z₀

/-- Every disc of a chart has harmonic functions with a pole in its inner part, of bounded
energy. -/
theorem exists_isPolarFunction (e : atlas ℂ X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ball c (5 * r) ⊆ e.1.target) (k : ℂ) :
    ∃ M : ℝ, ∀ z₀ ∈ ball c r, ∃ u F τ ψ, IsPolarFunction e c r k z₀ u F τ ψ ∧
      formEnergy (dbar F) ≤ M := by
  obtain ⟨M, hM⟩ := exists_cutoff_pole c hr k
  refine ⟨M, fun z₀ hz₀ => ?_⟩
  obtain ⟨q, φ, hqs, hφ, hφs, hqφ, hnear, hint, hφM⟩ := hM z₀ hz₀
  have h3 : closedBall c (3 * r) ⊆ e.1.target := (closedBall_subset_ball (by linarith)).trans hball
  have hqc : HasCompactSupport q :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hqs
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hφs
  have hφt := hφs.trans h3
  have hτ : chartForm e φ ∈ zeroOneForms X := chartForm_mem e hφ hφc hφt
  have hK : IsClosed (e.1.symm '' closedBall c (3 * r)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.1.continuousOn_symm.mono h3)).isClosed
  have hz₀t : z₀ ∈ e.1.target := hball (ball_subset_ball (by linarith) hz₀)
  have hev : ∀ θ : atlas ℂ X → ℂ → ℂ, (∀ e : atlas ℂ X, ContinuousOn (θ e) e.1.target) →
      (∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
        θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) →
      DifferentiableOn ℂ (θ e) (ball c (5 * r)) →
        formPairing (chartForm e φ) θ = π * k * θ e z₀ := fun θ hθc hθt hθ => by
    rw [← hint _ hθ, formPairing, integralForm_eq_setIntegral
      (isDensity_mul (fun e => (hτ e e).1.continuousOn) hθc (fun e e' => (hτ e e').2.2) hθt) e
      (hφc.isCompact.image_of_continuousOn (e.1.continuousOn_symm.mono hφt))
      (by rintro _ ⟨y, hy, rfl⟩; exact e.1.map_target (hφt hy))
      fun e' z _ hz => by simp [chartForm_eq_zero_of_notMem e e' hz]]
    simp only [chartForm_self e hφt]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hz (hφt h)]
  have hevθ : ∀ θ ∈ holomorphicOneForms X,
      formPairing (chartForm e φ) θ = π * k * θ e z₀ := fun θ hθ =>
    hev θ (fun e => (hθ e e).1.continuousOn) (fun e e' => (hθ e e').2.2) ((hθ e e).1.mono hball)
  obtain ⟨ψ, hψ⟩ := formToDual_surjective (dualPairing X ⟨-chartForm e φ, neg_mem hτ⟩)
  have hψc := conjForm_mem ψ.2
  obtain ⟨F, hF, hdF⟩ := (exists_dbar_eq_iff (neg_mem (add_mem hτ hψc))).2 fun θ hθ => by
    rw [formPairing_neg_left (add_mem hτ hψc) hθ, formPairing_add_left hτ hψc hθ,
      show formPairing (fun e z => conj (ψ.1 e z)) θ = formPairing (-chartForm e φ) θ from
        LinearMap.congr_fun hψ ⟨θ, hθ⟩, formPairing_neg_left hτ hθ, add_neg_cancel, neg_zero]
  refine ⟨e.1.source.indicator (q ∘ e.1), F, chartForm e φ, ψ.1, ⟨hball, hz₀, hF, hτ, ψ.2,
    fun x hx => ?_, fun z hz => ?_, fun e' z hz hz' => ?_, fun z hz => ?_, fun e' z hz hne => ?_,
    hdF, hev⟩, ?_⟩
  · exact indicator_apply_eq_zero.2 fun h => image_eq_zero_of_notMem_tsupport (f := q)
      fun h' => hx ⟨_, hqs h', e.1.left_inv h⟩
  · have hzt := hball (ball_subset_ball (by linarith) hz)
    rw [← (hnear z hz).1]
    exact (indicator_of_mem (e.1.map_target hzt) _).trans (congrArg q (e.1.right_inv hzt))
  · exact chartForm_eq_zero_of_notMem e e' fun h => hz' (image_mono hφs h)
  · rw [chartForm_self e hφt, (hnear z hz).2]
  · by_cases hs : e'.1.symm z ∈ e.1.source
    · set T := e'.1.symm.trans e.1
      have hzT : z ∈ T.source := ⟨hz, hs⟩
      have hev : e.1.source.indicator (q ∘ e.1) ∘ e'.1.symm =ᶠ[𝓝 z] q ∘ T := by
        filter_upwards [T.open_source.mem_nhds hzT] with y hy
        exact indicator_of_mem (show e'.1.symm y ∈ e.1.source from hy.2) _
      have hTd := differentiableAt_transition e e' hzT
      obtain ⟨h1, h2⟩ := hqφ (T z) fun h => hne (by
        rw [← h]
        exact (e.1.left_inv hs).symm)
      refine ⟨(h1.comp z (hTd.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).2, (wirtinger_comp_holomorphic h1 hTd).2, h2, chartForm,
        indicator_of_mem hzT]
    · have hev : e.1.source.indicator (q ∘ e.1) ∘ e'.1.symm =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds (hK.isOpen_compl.mem_nhds
          fun ⟨w, hw, h⟩ => hs (h ▸ e.1.map_target (h3 hw)))] with y hy
        exact indicator_apply_eq_zero.2 fun hys => image_eq_zero_of_notMem_tsupport (f := q)
          fun h => hy ⟨_, hqs h, e.1.left_inv hys⟩
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).2, (wirtinger_of_differentiableAt (differentiableAt_const _)).2,
        chartForm, indicator_of_notMem fun h => hs h.2]
  · have h1 := FarTopology.Beltrami.formEnergy_dbar_add_conj hF ψ.2
    have h2 : (dbar F + fun e z => conj (ψ.1 e z)) = -chartForm e φ := by
      rw [hdF, neg_add, neg_add_cancel_right]
    have h3 : formEnergy (-chartForm e φ) = formEnergy (chartForm e φ) := by
      simp [formEnergy]
    rw [h2, h3, formEnergy_chartForm e hφ hφc hφt] at h1
    linarith [formEnergy_nonneg ψ.1]

/-- Every point has harmonic functions with a pole there, cut off in a given neighbourhood. -/
theorem exists_isPolarFunction_of_mem_nhds (e : atlas ℂ X) {z₀ : ℂ} (hz₀ : z₀ ∈ e.1.target) (k : ℂ)
    {U : Set X} (hU : U ∈ 𝓝 (e.1.symm z₀)) :
    ∃ r u F τ ψ, IsPolarFunction e z₀ r k z₀ u F τ ψ ∧ e.1.symm '' ball z₀ (5 * r) ⊆ U := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.1.open_target.mem_nhds hz₀)
    (e.1.continuousAt_symm hz₀ hU))
  rw [← mul_div_cancel₀ R (by norm_num : (5 : ℝ) ≠ 0)] at hball
  obtain ⟨M, hM⟩ := exists_isPolarFunction e (by positivity : 0 < R / 5)
    (hball.trans inter_subset_left) k
  obtain ⟨u, F, τ, ψ, h, -⟩ := hM _ (mem_ball_self (by positivity))
  exact ⟨R / 5, u, F, τ, ψ, h, image_subset_iff.2 (hball.trans inter_subset_right)⟩

end FurtherTheory.RiemannRelations
