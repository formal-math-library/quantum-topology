/-
A bifold cylinder perturbation has at most one gradient at a connection.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.GaugeAnalysis.WebCompactForm

/-!
# Uniqueness of the gradient

The density of a one-form with itself is continuous, not negative, and positive where the form
does not vanish.  So a one-form orthogonal to all one-forms supported over small compact sets of
regular points is zero there, hence everywhere by continuity, as free points are dense.

## Main results

* `GaugeAnalysis.continuousOn_innerDensity`: densities are continuous.
* `GaugeAnalysis.isGradient_unique`, `GaugeAnalysis.gradient_eq_of_isGradient`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The inner product of one-forms for a positive matrix is positive. -/
theorem sum_inv_mul_innerEnd_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a : Fin n → End3} (ha : a ≠ 0) : 0 < ∑ μ, ∑ ν, G⁻¹ μ ν * innerEnd (a μ) (a ν) := by
  set v : Fin 3 → Fin 3 → Fin n → ℝ := fun k l μ => a μ (EuclideanSpace.single k 1) l with hv
  have e : ∑ μ, ∑ ν, G⁻¹ μ ν * innerEnd (a μ) (a ν) =
      (∑ k, ∑ l, v k l ⬝ᵥ G⁻¹ *ᵥ v k l) / 2 := by
    have e1 : ∀ μ ν, G⁻¹ μ ν * innerEnd (a μ) (a ν) =
        (∑ k, ∑ l, v k l μ * (G⁻¹ μ ν * v k l ν)) / 2 := fun μ ν => by
      simp only [innerEnd, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hv,
        ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [e1, ← Finset.sum_div, dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  obtain ⟨k, l, hkl⟩ : ∃ k l, v k l ≠ 0 := by
    by_contra h
    push Not at h
    refine ha (funext fun μ => ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k => PiLp.ext fun l => ?_))
    simpa [hv] using congrFun (h k l) μ
  have h0 : ∀ k l, 0 ≤ v k l ⬝ᵥ G⁻¹ *ᵥ v k l := fun k l => by
    simpa using hG.inv.posSemidef.dotProduct_mulVec_nonneg (v k l)
  rw [e]
  refine div_pos ?_ two_pos
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => ∑ l, v k l ⬝ᵥ G⁻¹ *ᵥ v k l)
    (fun k _ => Finset.sum_nonneg fun l _ => h0 k l) (Finset.mem_univ k))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => h0 k l) (Finset.mem_univ l))
  simpa using hG.inv.dotProduct_mulVec_pos hkl

/-- The density of a one-form with itself is not negative. -/
theorem innerDensity_self_nonneg (g : BifoldMetric A) (a : FrameOneForm A) {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) : 0 ≤ Perturbation.innerDensity g i a a x := by
  rcases eq_or_ne (a i x) 0 with h | h
  · exact (innerDensity_eq_zero_left g h).ge
  · exact mul_nonneg (Real.sqrt_nonneg _) (sum_inv_mul_innerEnd_pos (g.posDef_gram i x hx) h).le

/-- The density of a one-form with itself is positive where it does not vanish. -/
theorem innerDensity_self_pos (g : BifoldMetric A) {a : FrameOneForm A} {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) (h : a i x ≠ 0) :
    0 < Perturbation.innerDensity g i a a x :=
  mul_pos (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos)
    (sum_inv_mul_innerEnd_pos (g.posDef_gram i x hx) h)

/-- The density is additive in the first form. -/
theorem innerDensity_add_left (g : BifoldMetric A) (a a' b : FrameOneForm A) (i : A.Index)
    (x : Coord n) : Perturbation.innerDensity g i (a + a') b x =
      Perturbation.innerDensity g i a b x + Perturbation.innerDensity g i a' b x := by
  simp only [Perturbation.innerDensity, Pi.add_apply, innerEnd_add_left, mul_add,
    Finset.sum_add_distrib]

/-- The density is homogeneous in the first form. -/
theorem innerDensity_smul_left (g : BifoldMetric A) (c : ℝ) (a b : FrameOneForm A) (i : A.Index)
    (x : Coord n) : Perturbation.innerDensity g i (c • a) b x =
      c * Perturbation.innerDensity g i a b x := by
  simp only [Perturbation.innerDensity, Pi.smul_apply, innerEnd_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The density with a multiple of a form at a point. -/
theorem innerDensity_smul_right_of_eq (g : BifoldMetric A) {a b b' : FrameOneForm A}
    {i : A.Index} {x : Coord n} {c : ℝ} (h : b i x = c • b' i x) :
    Perturbation.innerDensity g i a b x = c * Perturbation.innerDensity g i a b' x := by
  simp only [Perturbation.innerDensity, h, Pi.smul_apply, innerEnd_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The density of two one-forms is continuous on each chart. -/
theorem continuousOn_innerDensity (g : BifoldMetric A) {a b : FrameOneForm A}
    (ha : P.IsOneForm a) (hb : P.IsOneForm b) (i : A.Index) :
    ContinuousOn (Perturbation.innerDensity g i a b) (A.domain i) := by
  have hG : ContinuousOn (g.gram i) (A.domain i) :=
    continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => (g.contDiffOn_gram i μ ν).continuousOn
  have hd : Continuous fun G : Matrix (Fin n) (Fin n) ℝ => G.det := continuous_id.matrix_det
  have hdet : ContinuousOn (fun x => (g.gram i x).det) (A.domain i) := hd.comp_continuousOn hG
  have hinv : ∀ μ ν, ContinuousOn (fun x => (g.gram i x)⁻¹ μ ν) (A.domain i) := fun μ ν => by
    have hadj : Continuous fun G : Matrix (Fin n) (Fin n) ℝ => G.adjugate μ ν :=
      continuous_id.matrix_adjugate.matrix_elem μ ν
    refine ((hdet.inv₀ fun x hx => (g.posDef_gram i x hx).det_pos.ne').mul
      (hadj.comp_continuousOn hG)).congr fun x _ => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rfl
  have hab : ∀ μ ν, ContinuousOn (fun x => innerEnd (a i x μ) (b i x ν)) (A.domain i) :=
    fun μ ν => continuous_innerEnd.comp_continuousOn (f := fun x => (a i x μ, b i x ν))
      ((ha.1 i μ).continuousOn.prodMk (hb.1 i ν).continuousOn)
  have hs : ContinuousOn (fun x => Real.sqrt (g.gram i x).det) (A.domain i) :=
    Real.continuous_sqrt.comp_continuousOn hdet
  have hsum : ContinuousOn
      (fun x => ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a i x μ) (b i x ν)) (A.domain i) :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      (hinv μ ν).mul (hab μ ν)
  exact hs.mul hsum

/-- The density of two one-forms is integrable over a compact set of a chart. -/
theorem integrableOn_innerDensity (g : BifoldMetric A) {a b : FrameOneForm A}
    (ha : P.IsOneForm a) (hb : P.IsOneForm b) {i : A.Index} {K : Set (Coord n)}
    (hK : IsCompact K) (hKd : K ⊆ A.domain i) :
    IntegrableOn (Perturbation.innerDensity g i a b) K :=
  ((continuousOn_innerDensity g ha hb i).mono hKd).integrableOn_compact hK

/-- Near every point of Euclidean space lie free points: a one-form that vanishes at the regular
points vanishes. -/
theorem eq_zero_of_regular {a : FrameOneForm A} (ha : P.IsOneForm a)
    (h : ∀ i x, A.IsRegularPoint i x → a i x = 0) : a = 0 := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · funext μ
    set γ : ℝ → Coord n := fun s => x + s • WithLp.toLp 2 fun _ => (1 : ℝ) with hγ
    have hγ0 : γ 0 = x := by simp [hγ]
    have hc : Continuous γ := by fun_prop
    have hfree : ∀ᶠ s in 𝓝[≠] (0 : ℝ), A.IsRegularPoint i (γ s) := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), γ s ∈ A.domain i :=
        nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
          ((A.isOpen_domain i).mem_nhds (by rwa [hγ0])))
      have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ k, γ s k ≠ 0 := by
        refine eventually_all.2 fun k => ?_
        by_cases hk : x k = 0
        · filter_upwards [self_mem_nhdsWithin] with s hs
          simpa [hγ, hk] using hs
        · refine nhdsWithin_le_nhds
            (((PiLp.continuous_apply 2 _ k).comp hc).continuousAt.eventually_ne ?_)
          simpa [hγ0] using hk
      filter_upwards [h1, h2] with s hs hs'
      refine ⟨hs, fun σ _ hσ => funext fun k => ?_⟩
      have := congrArg (fun y : Coord n => y k) hσ
      rcases Int.units_eq_one_or (σ k) with h1' | h1'
      · exact h1'
      · exfalso
        simp only [signAct, h1', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          neg_one_mul] at this
        exact hs' k (by linarith)
    have hlim : Tendsto (fun s => a i (γ s) μ) (𝓝[≠] 0) (𝓝 (a i x μ)) := by
      have := ((ha.1 i μ).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hx))
      exact (this.tendsto.comp (hγ0 ▸ hc.tendsto 0)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hfree] with s hs
    rw [h i _ hs]
    rfl
  · exact ha.2.1 i x hx

variable [IsManifold I ∞ M] [T2Space M]

/-- **Orthogonality to the forms with small support forces zero.** -/
theorem eq_zero_of_forall_setIntegral_eq_zero (g : BifoldMetric A) {a : FrameOneForm A}
    (ha : P.IsOneForm a)
    (h : ∀ (i : A.Index) (K : Set (Coord n)), IsCompact K → (∀ x ∈ K, A.IsRegularPoint i x) →
      InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
        (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
          ∫ x in K, Perturbation.innerDensity g i a b x = 0) : a = 0 := by
  refine eq_zero_of_regular ha fun i x hx => by_contra fun hne => ?_
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A hx
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨b, hb, hbV, hb0⟩ := exists_oneForm_of_chart P hVo hVreg himo hτ hτs
    (f := fun y μ => φ y • a i y μ)
    (fun μ => φ.contDiff.contDiffOn.smul ((ha.1 i μ).mono fun y hy => (hVreg hy).1))
    (fun y _ μ => by rw [star_smul, star_trivial, ha.2.2.1 i y μ, smul_neg])
    (isCompact_closedBall x r) hrV
    (fun y _ hy => funext fun μ => by
      rw [φ.zero_of_le_dist (le_of_lt (by simpa using hy)), zero_smul, Pi.zero_apply])
  have hinj : InjOn (A.chart i) (Metric.closedBall x r) := fun y hy z hz e => by
    rw [← hτ y (hrV hy), ← hτ z (hrV hz), e]
  have h0 := h i _ (isCompact_closedBall x r) (fun y hy => hVreg (hrV hy)) hinj b hb hb0
  have he : ∀ y ∈ Metric.closedBall x r, Perturbation.innerDensity g i a b y =
      φ y * Perturbation.innerDensity g i a a y := fun y hy =>
    innerDensity_smul_right_of_eq g (funext fun μ => by rw [hbV y (hrV hy)]; rfl)
  have hd : Metric.closedBall x r ⊆ A.domain i := fun y hy => (hVreg (hrV hy)).1
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun y hy => by
      rw [he y hy]
      exact mul_nonneg φ.nonneg (innerDensity_self_nonneg g a (hd hy))))
    (integrableOn_innerDensity g ha hb (isCompact_closedBall x r) hd)] at h0
  have hball := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall h0) Metric.isOpen_ball
    ((continuousOn_innerDensity g ha hb i).mono (Metric.ball_subset_closedBall.trans hd))
    continuousOn_const (Metric.mem_ball_self hr)
  rw [he x (Metric.mem_closedBall_self hr.le), φ.one_of_mem_closedBall
    (Metric.mem_closedBall_self (half_pos hr).le), one_mul] at hball
  exact (innerDensity_self_pos g hx.1 hne).ne' hball

variable {π : Perturbation A U w} {g : BifoldMetric A} {L : SpinLift P (U \ (S ∪ w))}
  {B ν ν' : FrameOneForm A}

/-- **A perturbation has at most one gradient.** -/
theorem isGradient_unique (h : π.IsGradient g L B ν) (h' : π.IsGradient g L B ν') : ν = ν' := by
  refine sub_eq_zero.1 ?_
  have e : ν - ν' = ν + (-1 : ℝ) • ν' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  refine eq_zero_of_forall_setIntegral_eq_zero g (isOneForm_add h.1 (isOneForm_smul _ h'.1))
    fun i K hK hreg hinj b hb hb0 => ?_
  simp only [innerDensity_add_left, innerDensity_smul_left]
  have hi := fun {c : FrameOneForm A} (hc : P.IsOneForm c) =>
    integrableOn_innerDensity g hc hb hK fun x hx => (hreg x hx).1
  rw [integral_add (hi h.1) ((hi h'.1).const_mul _), integral_const_mul,
    (h.2 i K hK hreg hinj b hb hb0).unique (h'.2 i K hK hreg hinj b hb hb0)]
  ring

/-- The gradient is any form with its defining property. -/
theorem gradient_eq_of_isGradient (h : π.IsGradient g L B ν) : π.gradient g L B = ν := by
  have hu : ∃! ν', π.IsGradient g L B ν' := ⟨ν, h, fun ν' h' => isGradient_unique h' h⟩
  rw [Perturbation.gradient, dif_pos hu]
  exact isGradient_unique hu.choose_spec.1 h

end GaugeAnalysis

end
