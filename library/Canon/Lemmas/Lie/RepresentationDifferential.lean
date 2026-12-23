/-
Smoothness and differentials of continuous representations of compact Lie groups.
-/
import Canon.Lemmas.Goldman.LieGroup.LogDerivative
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous representations of compact Lie groups are smooth

A continuous homomorphism `φ` from a compact Lie group to a finite dimensional algebra, multiplied
by its average against a bump function, is an integral depending differentiably on the point; so
it is differentiable at the identity, and the homomorphism law makes it smooth.  For an injective
`φ` the differential at the identity identifies the Lie algebra of the group with that of the
image and intertwines the adjoint action with conjugation.

## Main results

* `LieGroup.contDiffOn_rep_param`, `LieGroup.contMDiff_rep`: smoothness.
* `LieGroup.hasFDerivAt_rep_comp`, `LieGroup.hasFDerivAt_rep_comp_right`: the chain rule.
* `LieGroup.repDeriv_chartAd`: equivariance.
* `LieGroup.repDeriv_injective`, `LieGroup.range_repDeriv`: the Lie algebra of the image.
-/

open Filter Function MeasureTheory Metric NormedSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

open ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]


/-- The differential at the identity of a homomorphism, read in the chart. -/
def repDeriv (φ : G →* A) : E →L[ℝ] A :=
  fderiv ℝ (fun a => φ (param 𝓘(ℝ, E) G a)) (origin 𝓘(ℝ, E) G)

variable [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
  [FiniteDimensional ℝ A] {φ : G →* A} (hφ : Continuous φ)

include hφ in
/-- A continuous homomorphism is differentiable at the identity. -/
theorem differentiableAt_rep_param :
    DifferentiableAt ℝ (fun a => φ (param 𝓘(ℝ, E) G a)) (origin 𝓘(ℝ, E) G) := by
  let p₁ := param 𝓘(ℝ, E) G
  let o₁ := origin 𝓘(ℝ, E) G
  let c₁ := chart 𝓘(ℝ, E) G
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p₁ o₁ := contMDiffAt_param _ hs
  have hp1 : p₁ o₁ = 1 := param_origin _
  have hH : ContDiffAt ℝ ∞ (fun z : E × E => c₁ ((p₁ z.1)⁻¹ * p₁ z.2)) (o₁, o₁) :=
    contDiffAt_chart_comp_of_eq_one _ (contMDiffAt_mul_uncurry _ hp.inv hp) (by simp [hp1])
  obtain ⟨K, t, ht, hlip⟩ := (hH.of_le (by simp)).exists_lipschitzOnWith (𝕂 := ℝ)
  have hev : ∀ᶠ z : E × E in 𝓝 (o₁, o₁), z ∈ t ∧
      (p₁ z.1)⁻¹ * p₁ z.2 ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source ∧
      DifferentiableAt ℝ (fun w : E × E => c₁ ((p₁ w.1)⁻¹ * p₁ w.2)) z := by
    refine Eventually.and ht ((eventually_mem_chart _ (contMDiffAt_mul_uncurry _ hp.inv
        hp).continuousAt
      (by simp [hp1])).and ?_)
    filter_upwards [(hH.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hprod : ∀ a ∈ ball o₁ r, ∀ y ∈ ball o₁ r, (a, y) ∈ ball (o₁, o₁) r := fun a ha y hy => by
    rw [← ball_prod_same]
    exact ⟨ha, hy⟩
  have hU : (extChartAt 𝓘(ℝ, E) (1 : G)).source ∩ c₁ ⁻¹' ball o₁ r ∈ 𝓝 (1 : G) :=
    inter_mem (extChartAt_source_mem_nhds 1)
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).preimage_mem_nhds (ball_mem_nhds o₁ hr))
  have hcont : ∀ᶠ z : E × E in 𝓝 (o₁, o₁),
      p₁ z.1 * p₁ z.2 ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source ∩ c₁ ⁻¹' ball o₁ r :=
    (contMDiffAt_mul_uncurry _ hp hp).continuousAt.preimage_mem_nhds (by simpa [hp1] using hU)
  have hnear : ∀ᶠ a in 𝓝 o₁,
      a ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target ∧ ‖φ (p₁ a) - 1‖ < 1 / 2 := by
    refine Eventually.and ((isOpen_extChartAt_target (1 : G)).mem_nhds hs) ?_
    have h : Tendsto (fun a => ‖φ (p₁ a) - 1‖) (𝓝 o₁) (𝓝 0) := by
      have h' := ((hφ.continuousAt.comp hp.continuousAt).sub
        (continuousAt_const (y := (1 : A)))).norm
      simpa [ContinuousAt, hp1] using h'
    exact h.eventually_lt_const (by norm_num)
  obtain ⟨ρ₁, hρ₁, hsum⟩ := Metric.eventually_nhds_iff_ball.1 hcont
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ :=
    ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, min_le_left _ _, min_le_right _ _⟩
  let b : ContDiffBump o₁ := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hbt : closedBall o₁ (ρ / 2) ⊆ ball o₁ ρ :=
      closedBall_subset_ball (by linarith)
  classical
  let S : Set G := (extChartAt 𝓘(ℝ, E) (1 : G)).source
  let ψ : G → ℝ := S.indicator fun x => b (c₁ x)
  have hψsupp : ∀ x, ψ x ≠ 0 → x ∈ S ∧ c₁ x ∈ ball o₁ ρ := fun x hx => by
    have hxS : x ∈ S := Set.mem_of_indicator_ne_zero hx
    refine ⟨hxS, hbt (ball_subset_closedBall ?_)⟩
    rw [← b.support_eq]
    simpa [ψ, Set.indicator_of_mem hxS] using hx
  have hψc : Continuous ψ := by
    have hC : IsCompact (p₁ '' closedBall o₁ (ρ / 2)) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm 1).mono
        fun a ha => (hsmall a (ball_subset_ball hρ2 (hbt ha))).1)
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ S
    · refine ContinuousAt.congr (f := fun x => b (c₁ x))
        (b.continuous.continuousAt.comp (continuousAt_extChartAt' hx)) ?_
      filter_upwards [(isOpen_extChartAt_source 1).mem_nhds hx] with y hy
      exact (Set.indicator_of_mem hy (fun x => b (c₁ x))).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hxC : x ∉ p₁ '' closedBall o₁ (ρ / 2) := by
        rintro ⟨a, ha, rfl⟩
        exact hx ((extChartAt 𝓘(ℝ, E) (1 : G)).map_target
          (hsmall a (ball_subset_ball hρ2 (hbt ha))).1)
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
      refine (by_contra fun hne => hy ⟨c₁ y, ?_, (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv
        (Set.mem_of_indicator_ne_zero (Ne.symm hne))⟩)
      have hyS : y ∈ S := Set.mem_of_indicator_ne_zero (Ne.symm hne)
      refine ball_subset_closedBall ?_
      rw [← b.support_eq]
      simpa [ψ, Set.indicator_of_mem hyS] using Ne.symm hne
  let δ := min r ρ
  have hδ : 0 < δ := lt_min hr hρ
  obtain ⟨Lb, hLb⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  have hF : ∀ x : G, LipschitzOnWith (Lb * K)
      (fun a => ψ ((p₁ a)⁻¹ * x)) (ball o₁ δ) ∧
      DifferentiableAt ℝ (fun a => ψ ((p₁ a)⁻¹ * x)) o₁ := fun x => by
    by_cases hx : x ∈ S ∧ c₁ x ∈ ball o₁ r
    · have hxy : p₁ (c₁ x) = x := (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hx.1
      have heq : ∀ a ∈ ball o₁ r, ψ ((p₁ a)⁻¹ * x) = b (c₁ ((p₁ a)⁻¹ * p₁ (c₁ x))) := fun a ha => by
        rw [hxy]
        refine Set.indicator_of_mem ?_ _
        have := (hball _ (hprod a ha _ hx.2)).2.1
        rwa [hxy] at this
      refine ⟨?_, ?_⟩
      · refine (LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => ?_)
        have ha1 := ball_subset_ball (min_le_left r ρ) ha
        have ha2 := ball_subset_ball (min_le_left r ρ) ha'
        rw [heq a ha1, heq a' ha2, NNReal.coe_mul, mul_assoc]
        refine (hLb.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ Lb.coe_nonneg)
        refine (hlip.dist_le_mul _ (hball _ (hprod a ha1 _ hx.2)).1 _
          (hball _ (hprod a' ha2 _ hx.2)).1).trans ?_
        simp [Prod.dist_eq]
      · refine DifferentiableAt.congr_of_eventuallyEq ?_
          (Eventually.mono (ball_mem_nhds o₁ hr) heq)
        have hd : DifferentiableAt ℝ (fun a => c₁ ((p₁ a)⁻¹ * p₁ (c₁ x))) o₁ :=
          (hball _ (hprod _ (mem_ball_self hr) _ hx.2)).2.2.comp (f := fun a => (a, c₁ x)) o₁
            (differentiableAt_id.prodMk (differentiableAt_const _))
        exact ((b.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp o₁ hd
    · have h0 : ∀ a ∈ ball o₁ δ, ψ ((p₁ a)⁻¹ * x) = 0 := fun a ha => by
        by_contra hne
        obtain ⟨hS', hc'⟩ := hψsupp _ hne
        have hz : (a, c₁ ((p₁ a)⁻¹ * x)) ∈ ball (o₁, o₁) ρ₁ := by
          rw [← ball_prod_same]
          exact ⟨ball_subset_ball ((min_le_right _ _).trans hρ1) ha, ball_subset_ball hρ1 hc'⟩
        have := hsum _ hz
        rw [show p₁ (c₁ ((p₁ a)⁻¹ * x)) = (p₁ a)⁻¹ * x from
          (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hS', mul_inv_cancel_left] at this
        exact hx this
      refine ⟨LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => ?_, ?_⟩
      · rw [h0 a ha, h0 a' ha', dist_self]
        positivity
      · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (ball_mem_nhds o₁ hδ) h0)
  obtain ⟨C, hC⟩ := (isCompact_range hφ).isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (φ 1)).trans (hC _ ⟨1, rfl⟩)
  set L : NNReal := Lb * K
  have hint : ∀ a, Integrable (fun x => ψ ((p₁ a)⁻¹ * x) • φ x) μ := fun a =>
    ((hψc.comp (continuous_const_mul _)).smul hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hder := (hasFDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun a x => ψ ((p₁ a)⁻¹ * x) • φ x)
    (F' := fun x => fderiv ℝ (fun a => ψ ((p₁ a)⁻¹ * x) • φ x) o₁) (bound := fun _ => L * C)
    (ball_mem_nhds o₁ hδ) (Eventually.of_forall fun a => (hint
        a).aestronglyMeasurable) (hint o₁)
    ?_ (Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => ((hF x).2.smul_const _).hasFDerivAt)).2
  · have hψφ : Integrable (fun x => ψ x • φ x) μ :=
      (hψc.smul hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set M := ∫ x, ψ x • φ x ∂μ with hM
    have hleft : ∀ a, φ (p₁ a) * M = ∫ x, ψ ((p₁ a)⁻¹ * x) • φ x ∂μ := fun a => by
      rw [← integral_mul_left_eq_self (fun x => ψ ((p₁ a)⁻¹ * x) • φ x) (p₁ a), hM]
      refine ((ContinuousLinearMap.mul ℝ A (φ (p₁ a))).integral_comp_comm hψφ).symm.trans ?_
      simp [map_mul]
    have hψ0 : ∀ x, 0 ≤ ψ x := fun x => Set.indicator_nonneg (fun y _ => b.nonneg) x
    have hψi := hψc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hs1 : 0 < ∫ x, ψ x ∂μ := by
      refine hψc.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) hψ0 (x := 1) ?_
      simp [ψ, c₁, o₁, Set.indicator_of_mem (show (1 : G) ∈ S from mem_extChartAt_source 1),
        b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    set s := ∫ x, ψ x ∂μ
    have hM1 : ‖M - s • 1‖ ≤ 1 / 2 * s := by
      rw [hM, ← integral_smul_const, ← integral_sub hψφ (hψi.smul_const _), ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hψi.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hψ0 x), mul_comm (1 / 2 : ℝ)]
      rcases eq_or_ne (ψ x) 0 with h | h
      · simp [h]
      · obtain ⟨hxS, hxc⟩ := hψsupp x h
        have := (hsmall _ (ball_subset_ball hρ2 hxc)).2
        rw [show p₁ (c₁ x) = x from (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hxS] at this
        exact mul_le_mul_of_nonneg_left this.le (hψ0 x)
    have hu : IsUnit (s⁻¹ • M) := by
      rw [← sub_sub_cancel (1 : A) (s⁻¹ • M)]
      refine isUnit_one_sub_of_norm_lt_one ?_
      rw [show (1 : A) - s⁻¹ • M = s⁻¹ • (s • 1 - M) by
        rw [smul_sub, inv_smul_smul₀ hs1.ne'], norm_smul, norm_sub_rev, norm_inv,
        Real.norm_of_nonneg hs1.le, inv_mul_lt_iff₀ hs1]
      linarith
    obtain ⟨u, hu'⟩ := hu
    refine ((hder.differentiableAt.mul_const (s⁻¹ • (↑u⁻¹ : A))).congr_of_eventuallyEq
      (Eventually.of_forall fun a => ?_))
    show φ (p₁ a) = (∫ x, ψ ((p₁ a)⁻¹ * x) • φ x ∂μ) * (s⁻¹ • ↑u⁻¹)
    rw [← hleft, mul_smul_comm, mul_assoc, show M = s • (u : A) by
      rw [hu', smul_inv_smul₀ hs1.ne'], smul_mul_assoc, u.mul_inv, mul_smul_comm, mul_one,
      inv_smul_smul₀ hs1.ne']
  · let bE := Module.finBasis ℝ E
    let co : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
      LinearMap.toContinuousLinearMap (bE.coord i)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (k : ℕ) x => ∑ i, (co i).smulRight
      ((k : ℝ) • (ψ ((p₁ (o₁ + (k : ℝ)⁻¹ • bE i))⁻¹ * x) • φ x - ψ ((p₁ o₁)⁻¹ * x) • φ x)))
      (fun k => Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
    · exact continuous_finsetSum _ fun i _ => (ContinuousLinearMap.smulRightL ℝ E A (co
          i)).continuous.comp
        (((((hψc.comp (continuous_const_mul _)).smul hφ).sub
          ((hψc.comp (continuous_const_mul _)).smul hφ))).const_smul (k : ℝ))
    · have hd := (((hF x).2.smul_const (φ x)).hasFDerivAt)
      convert tendsto_finsetSum Finset.univ fun i _ =>
        ((ContinuousLinearMap.smulRightL ℝ E A (co i)).continuous.tendsto _).comp
          (hd.lim (bE i) (c := fun k : ℕ => (k : ℝ))
            (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)) using 1
      · rfl
      · congr 1
        refine ContinuousLinearMap.ext fun v => ?_
        conv_lhs => rw [← bE.sum_repr v, map_sum]
        simp [co]
  · refine LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L * C), dist_eq_norm,
      ← sub_smul, norm_smul, mul_comm (L : ℝ), mul_assoc, mul_comm C]
    exact mul_le_mul ((hF x).1.dist_le_mul a ha a' ha') (hC _ ⟨x, rfl⟩) (norm_nonneg _)
      (by positivity)

include hφ in
/-- The differential at the identity. -/
theorem hasFDerivAt_rep_param :
    HasFDerivAt (fun a => φ (param 𝓘(ℝ, E) G a)) (repDeriv φ) (origin 𝓘(ℝ, E) G) :=
  (differentiableAt_rep_param hφ).hasFDerivAt

include hφ in
/-- **The chain rule.** The derivative of a representation along a smooth map is given by the
differential at the identity and the logarithmic derivative. -/
theorem hasFDerivAt_rep_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P → G}
    {p : P} (hx : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ x p) :
    HasFDerivAt (fun q => φ (x q))
      (ContinuousLinearMap.mul ℝ A (φ (x p)) ∘L repDeriv φ ∘L logDeriv 𝓘(ℝ, E) x p) p := by
  let p₁ := param 𝓘(ℝ, E) G
  let o₁ := origin 𝓘(ℝ, E) G
  let c₁ := chart 𝓘(ℝ, E) G
  have hxs : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => (x p)⁻¹ * x q) p := contMDiffAt_const.mul hx
  have hd : HasFDerivAt (fun q => c₁ ((x p)⁻¹ * x q)) (logDeriv 𝓘(ℝ, E) x p) p :=
    ((contDiffAt_chart_comp_of_eq_one _ hxs (inv_mul_cancel _)).differentiableAt
      (by simp)).hasFDerivAt
  have hval : c₁ ((x p)⁻¹ * x p) = o₁ := by rw [inv_mul_cancel]
  have h := ((hval ▸ hasFDerivAt_rep_param hφ :
    HasFDerivAt (fun a => φ (p₁ a)) (repDeriv φ) (c₁ ((x p)⁻¹ * x p))).comp p hd)
  refine ((ContinuousLinearMap.mul ℝ A (φ (x p))).hasFDerivAt.comp p h).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart 𝓘(ℝ, E) hxs.continuousAt (inv_mul_cancel _)] with q hq
  show φ (x q) = φ (x p) * φ (p₁ (c₁ ((x p)⁻¹ * x q)))
  rw [show p₁ (c₁ ((x p)⁻¹ * x q)) = (x p)⁻¹ * x q from
    (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hq, ← map_mul, mul_inv_cancel_left]

include hφ in
/-- A continuous homomorphism is smooth in the chart at the identity. -/
theorem contDiffOn_rep_param :
    ContDiffOn ℝ ∞ (fun a => φ (param 𝓘(ℝ, E) G a)) (extChartAt 𝓘(ℝ, E) (1 : G)).target := by
  let p₁ := param 𝓘(ℝ, E) G
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hT := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hd : ∀ a ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target, HasFDerivAt (fun a => φ (p₁ a))
      (ContinuousLinearMap.mul ℝ A (φ (p₁ a)) ∘L repDeriv φ ∘L chartLogDeriv 𝓘(ℝ, E) G a) a :=
    fun a ha => hasFDerivAt_rep_comp hφ (contMDiffAt_param _ ha)
  refine contDiffOn_infty.2 fun k => ?_
  induction k with
  | zero => exact contDiffOn_zero.2 fun a ha => (hd a ha).continuousAt.continuousWithinAt
  | succ k ih =>
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hT).2
      ⟨fun a ha => (hd a ha).differentiableAt.differentiableWithinAt,
        fun h => absurd h (WithTop.natCast_ne_top k), ?_⟩
    refine ContDiffOn.congr ?_ fun a ha => (hd a ha).fderiv
    have hK : ContDiffOn ℝ k (chartLogDeriv 𝓘(ℝ, E) G) (extChartAt 𝓘(ℝ, E) (1 : G)).target :=
      fun a ha => ((contDiffAt_logDeriv _ (contMDiffAt_param _ ha)).of_le
        (by exact_mod_cast le_top)).contDiffWithinAt
    exact ((ContinuousLinearMap.mul ℝ A).contDiff.comp_contDiffOn ih).clm_comp
      (contDiffOn_const.clm_comp hK)

include hφ in
/-- A continuous homomorphism to a finite dimensional algebra is smooth. -/
theorem contMDiff_rep : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ φ := by
  intro g
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ φ 1 := by
    have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
    refine ((((contDiffOn_rep_param hφ).contDiffAt ((isOpen_extChartAt_target 1).mem_nhds
      hs)).contMDiffAt).comp 1 (contMDiffAt_extChartAt (n := ∞))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with y hy
    simp only [comp_apply]
    exact congrArg φ ((extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hy).symm
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => g⁻¹ * y) g :=
    contMDiffAt_const.mul contMDiffAt_id
  have h := (((ContinuousLinearMap.mul ℝ A (φ g)).contMDiff (n := ∞)).contMDiffAt).comp g
    ((inv_mul_cancel g ▸ h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ φ (g⁻¹ * g)).comp g h2)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  show φ y = φ g * φ (g⁻¹ * y)
  rw [← map_mul, mul_inv_cancel_left]

include hφ in
/-- The differential intertwines the adjoint action with conjugation. -/
theorem repDeriv_chartAd (g : G) (v : E) :
    repDeriv φ (chartAd 𝓘(ℝ, E) g v) = φ g * repDeriv φ v * φ g⁻¹ := by
  let p₁ := param 𝓘(ℝ, E) G
  let o₁ := origin 𝓘(ℝ, E) G
  have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a => g * p₁ a * g⁻¹) o₁ :=
    (contMDiffAt_const.mul (contMDiffAt_param _ hs)).mul contMDiffAt_const
  have h1 := hasFDerivAt_rep_comp hφ hx
  have h2 : HasFDerivAt (fun a => φ (g * p₁ a * g⁻¹))
      (ContinuousLinearMap.mulLeftRight ℝ A (φ g) (φ g⁻¹) ∘L repDeriv φ) o₁ :=
    ((ContinuousLinearMap.mulLeftRight ℝ A (φ g) (φ g⁻¹)).hasFDerivAt.comp o₁
      (hasFDerivAt_rep_param hφ)).congr_of_eventuallyEq (Eventually.of_forall fun a => by simp [p₁])
  have he : logDeriv 𝓘(ℝ, E) (fun a => g * p₁ a * g⁻¹) o₁ = chartAd 𝓘(ℝ, E) g := by
    rw [logDeriv_of_eq_one _ (by simp only [p₁, o₁, param_origin, mul_one, mul_inv_cancel])]
    rfl
  have h := DFunLike.congr_fun (h1.unique h2) v
  rw [he] at h
  simpa [p₁, o₁, param_origin] using h

include hφ in
/-- The chain rule on the right. -/
theorem hasFDerivAt_rep_comp_right {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → G} {p : P} (hx : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ x p) :
    HasFDerivAt (fun q => φ (x q)) ((ContinuousLinearMap.mul ℝ A).flip (φ (x p)) ∘L repDeriv φ ∘L
      chartAd 𝓘(ℝ, E) (x p) ∘L logDeriv 𝓘(ℝ, E) x p) p := by
  refine (hasFDerivAt_rep_comp hφ hx).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, repDeriv_chartAd hφ]
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

section Injective

variable (hinj : Injective φ)

include hφ hinj in
/-- The differential of an injective representation is injective: otherwise the representation
would be constant along a curve. -/
theorem repDeriv_injective : Injective (repDeriv (E := E) φ) := by
  let p₁ := param 𝓘(ℝ, E) G
  let o₁ := origin 𝓘(ℝ, E) G
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hT := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  let V : E → E := fun a => (chartLogDeriv 𝓘(ℝ, E) G a).inverse w
  have hK : ContDiffAt ℝ 1 (chartLogDeriv 𝓘(ℝ, E) G) o₁ :=
    (contDiffAt_logDeriv _ (contMDiffAt_param _ hs)).of_le (by simp)
  have hinv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (chartLogDeriv 𝓘(ℝ, E) G o₁) := by
    rw [chartLogDeriv_origin]
    exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E)
  have hV : ContDiffAt ℝ 1 V o₁ := (hinv.comp o₁ hK).clm_apply contDiffAt_const
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
      hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target ∧
      chartLogDeriv 𝓘(ℝ, E) G (α t) ∈
        Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) ∧ t ∈ Set.Ioo (0 - ε) (0 + ε) := by
    have hc : ContinuousAt α 0 := (hα 0 ⟨by linarith, by linarith⟩).continuousAt
    refine Eventually.and (hc.preimage_mem_nhds (by rw [hα0]; exact hT.mem_nhds hs))
      (Eventually.and ?_ (Ioo_mem_nhds (by linarith) (by linarith)))
    refine hc.tendsto.eventually (p := fun a => chartLogDeriv 𝓘(ℝ, E) G a ∈
      Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) ?_
    rw [hα0]
    exact hK.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨ContinuousLinearEquiv.refl ℝ E, (chartLogDeriv_origin (G := G) 𝓘(ℝ, E)).symm⟩)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hconst : ∀ t ∈ ball (0 : ℝ) η, φ (p₁ (α t)) = φ (p₁ (α 0)) := by
    have hder : ∀ t ∈ ball (0 : ℝ) η, HasDerivAt (fun t => φ (p₁ (α t))) 0 t := fun t ht => by
      obtain ⟨hat, ⟨e, he⟩, htI⟩ := hball t ht
      have h := (hasFDerivAt_rep_comp hφ (contMDiffAt_param _ hat)).comp_hasDerivAt t (hα t htI)
      refine h.congr_deriv ?_
      show φ (p₁ (α t)) *
        repDeriv φ (chartLogDeriv 𝓘(ℝ, E) G (α t) ((chartLogDeriv 𝓘(ℝ, E) G (α t)).inverse w)) = 0
      rw [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, hw, mul_zero]
    intro t ht
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball 0 η).isPreconnected
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hder s hs).deriv) ht (mem_ball_self hη)
  have heq : α =ᶠ[𝓝 0] fun _ => o₁ := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hη] with t ht
    have h := hinj (hconst t ht)
    rw [hα0] at h
    exact (extChartAt 𝓘(ℝ, E) (1 : G)).symm.injOn (hball t ht).1 hs h
  have h0 := (hα 0 ⟨by linarith, by linarith⟩).unique
    ((hasDerivAt_const (0 : ℝ) o₁).congr_of_eventuallyEq heq)
  simpa [V, o₁, hα0, chartLogDeriv_origin] using h0

include hφ hinj in
/-- **The Lie algebra of the image** is the image of the differential. -/
theorem range_repDeriv :
    Set.range (repDeriv (E := E) φ) = Gauge.lieAlgebra (MonoidHom.mrange φ) := by
  let p₁ := param 𝓘(ℝ, E) G
  let o₁ := origin 𝓘(ℝ, E) G
  let c₁ := chart 𝓘(ℝ, E) G
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hcl : IsClosed (MonoidHom.mrange φ : Set A) := (isCompact_range hφ).isClosed
  have hmi : ∀ y ∈ MonoidHom.mrange φ, ∃ z ∈ MonoidHom.mrange φ, y * z = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨φ g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  have hp1 : p₁ o₁ = 1 := param_origin _
  have hF : HasFDerivAt (fun a => φ (p₁ a)) (repDeriv φ) o₁ := hasFDerivAt_rep_param hφ
  refine Set.Subset.antisymm ?_ fun X hX => ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hcl hmi 𝔤 h𝔤
    have hv : HasDerivAt (fun t : ℝ => φ (p₁ (o₁ + t • v))) (repDeriv φ v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun a => φ (p₁ a)) (l' := repDeriv φ)
        (f := fun t : ℝ => o₁ + t • v) 0 (by simpa using hF)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add o₁)
    have h1 : φ (p₁ (o₁ + (0 : ℝ) • v)) = 1 := by rw [zero_smul, add_zero, hp1, map_one]
    have hev : (fun t : ℝ => φ (p₁ (o₁ + t • v))) =ᶠ[𝓝 0]
        fun t => exp (log (φ (p₁ (o₁ + t • v)))) := by
      filter_upwards [hv.continuousAt.tendsto.eventually (h1 ▸ hexp)] with t ht
      exact (ht ⟨_, rfl⟩).symm
    set q := fun t : ℝ => log (φ (p₁ (o₁ + t • v))) with hqdef
    have hq0 : q 0 = 0 := by simp only [hqdef]; rw [h1, hlog1]
    have hlog : DifferentiableAt ℝ log (φ (p₁ (o₁ + (0 : ℝ) • v))) := h1 ▸ hdiff.self_of_nhds
    have hq : HasDerivAt q (fderiv ℝ log (φ (p₁ (o₁ + (0 : ℝ) • v))) (repDeriv φ v)) 0 :=
      hlog.hasFDerivAt.comp_hasDerivAt 0 hv
    have he : HasDerivAt (fun t => exp (q t))
        (fderiv ℝ log (φ (p₁ (o₁ + (0 : ℝ) • v))) (repDeriv φ v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l' := (1 : A →L[ℝ] A)) 0 (by
        rw [hq0]
        exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt) hq
    rw [hv.unique (he.congr_of_eventuallyEq hev)]
    refine (h𝔤 _).1 (𝔤.closed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope.1 hq) (Eventually.of_forall fun t => ?_))
    rw [slope_def_module, hq0]
    simp only [SetLike.mem_coe]
    exact 𝔤.smul_mem _ (by rw [sub_zero]; exact hmem _)
  · obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
    let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
    have hLv : ∀ v, Lc (repDeriv φ v) = v := fun v => LinearMap.congr_fun hL v
    have hstrict : HasStrictFDerivAt (fun a => Lc (φ (p₁ a)))
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) o₁ := by
      have h := ((contDiffOn_rep_param (E := E) hφ).contDiffAt
        ((isOpen_extChartAt_target 1).mem_nhds (mem_extChartAt_target 1))).hasStrictFDerivAt'
          hF (by simp)
      refine (Lc.hasStrictFDerivAt.comp o₁ h).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      exact hLv v
    choose g hg using hX
    have hgc : Tendsto g (𝓝 0) (𝓝 1) := by
      rw [(hφ.isClosedEmbedding hinj).isEmbedding.isInducing.tendsto_nhds_iff]
      refine Continuous.tendsto' ?_ 0 _ (by rw [Function.comp_apply, hg, zero_smul,
        NormedSpace.exp_zero, map_one])
      exact (show (φ ∘ g) = fun t : ℝ => exp (t • X) from funext hg) ▸
        exp_continuous.comp (continuous_id.smul continuous_const)
    set a := fun t => c₁ (g t) with hadef
    have hat : Tendsto a (𝓝 0) (𝓝 o₁) :=
      (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp hgc
    have hga : ∀ᶠ t in 𝓝 (0 : ℝ), φ (p₁ (a t)) = exp (t • X) := by
      filter_upwards [hgc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))] with t ht
      rw [hadef, show p₁ (c₁ (g t)) = g t from (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv ht, hg]
    set inv := hstrict.localInverse (fun a => Lc (φ (p₁ a))) _ o₁
    have hae : a =ᶠ[𝓝 0] fun t => inv (Lc (exp (t • X))) := by
      filter_upwards [hga, hat.eventually hstrict.eventually_left_inverse] with t h1 h2
      rw [← h1]
      exact h2.symm
    have hexp' : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have ha0 : a 0 = o₁ := by
      have h : g 0 = 1 := hinj (by rw [hg, zero_smul, NormedSpace.exp_zero, map_one])
      rw [hadef]
      simp only [h, c₁, o₁]
    have ha : HasDerivAt a (Lc X) 0 := by
      refine (HasFDerivAt.comp_hasDerivAt (l' := ContinuousLinearMap.id ℝ E) 0 ?_
        (Lc.hasFDerivAt.comp_hasDerivAt 0 hexp')).congr_of_eventuallyEq hae
      have hi := hstrict.to_localInverse.hasFDerivAt
      rw [ContinuousLinearEquiv.refl_symm] at hi
      simpa [inv, hp1, HasStrictFDerivAt.localInverse] using hi
    refine ⟨Lc X, ?_⟩
    exact ((show HasFDerivAt (fun a => φ (p₁ a)) (repDeriv φ) (a 0) by
      rw [ha0]; exact hF).comp_hasDerivAt 0 ha).unique (hexp'.congr_of_eventuallyEq hga)

end Injective

end LieGroup
