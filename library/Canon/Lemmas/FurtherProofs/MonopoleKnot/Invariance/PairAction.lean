/-
Gauge transformations act on pairs of a form and a spinor of class `L²` and `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.GaugeGroup

/-!
# The action of gauge transformations on pairs

The bounded gauge transformations act on the variations of a pair of a one-form and a spinor: by
isometries on those which are square integrable, and by isomorphisms on those of class `L²_1`.

## Main definitions

* `FurtherProofs.MonopoleKnot.turnLp g`: the action on pairs of class `L²`.
* `FurtherProofs.MonopoleKnot.turnJets S g`: the action on pairs of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem turnPair_turnPair_inv (z : Circle) (p : PairSpace) :
    turnPair z (turnPair (z⁻¹ : Circle) p) = p := by
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  show phase z (phase (z⁻¹ : Circle) p.snd) = p.snd
  rw [← phase_mul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, phase_one]

theorem turnPair_inv_turnPair (z : Circle) (p : PairSpace) :
    turnPair (z⁻¹ : Circle) (turnPair z p) = p := by
  simpa using turnPair_turnPair_inv z⁻¹ p

theorem continuous_turnPair : Continuous turnPair :=
  continuous_clm_apply.2 fun p => (prod_continuous_toLp 2 _ _).comp
    (continuous_const.prodMk (phase.flip p.snd).continuous_of_finiteDimensional)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The derivative of a transform.** -/
theorem deriv_turnPair (g : boundedGaugeGroup T) {w : M → PairSpace} {x : M}
    (hw : S.pairs.IsDiffAt w x) (i : Fin 4) :
    S.pairs.deriv i (fun y => turnPair (g.1 y) (w y)) x =
      turnPair (g.1 x) (S.pairs.deriv i w x) +
        gaugeForm T (fun y => (g.1 y : ℂ)) x i •
          toLp 2 (0, phase (Complex.I * g.1 x) (w x).snd) := by
  obtain ⟨h1, h2⟩ := MetricBundle.isDiffAt_prod.1 hw
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (g.1 y : ℂ)) x :=
    g.2.1.mdifferentiableAt (by simp)
  have hg : (MetricBundle.trivial T ℂ).IsDiffAt (fun y => (g.1 y : ℂ)) x :=
    MetricBundle.isDiffAt_trivial.2 hd
  have h3 : S.pairs.IsDiffAt (fun y => turnPair (g.1 y) (w y)) x :=
    MetricBundle.isDiffAt_prod.2 ⟨h1, S.isParallelPairing_phase.isDiffAt hg h2⟩
  have h4 : S.plus.deriv i (fun y => phase (g.1 y) (w y).snd) x =
      phase (g.1 x) (S.plus.deriv i (fun y => (w y).snd) x) +
        gaugeForm T (fun y => (g.1 y : ℂ)) x i • phase (Complex.I * g.1 x) (w x).snd := by
    rw [S.isParallelPairing_phase.deriv hg h2, MetricBundle.deriv_trivial,
      frameDeriv_eq_gaugeForm_smul hd (.of_forall fun y => (g.1 y).norm_coe), map_smul,
      LinearMap.smul_apply, add_comm]
  rw [MetricBundle.deriv_prod h3, MetricBundle.deriv_prod hw]
  refine ofLp_injective 2 (Prod.ext (Eq.symm ?_) h4)
  exact (congrArg _ (smul_zero _)).trans (add_zero _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The action of a gauge transformation is a bounded field of linear maps. -/
theorem memLp_top_turnPair (g : boundedGaugeGroup T) :
    MemLp (fun x => turnPair (g.1 x)) ∞ T.volume := by
  have h1 : StronglyMeasurable fun x => turnPair (g.1 x) :=
    continuous_turnPair.comp_stronglyMeasurable g.2.1.continuous.stronglyMeasurable
  refine memLp_top_of_bound (E := PairSpace →L[ℝ] PairSpace) h1.aestronglyMeasurable 1
    (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_)
  exact (norm_turnPair_apply (g.1 x) p).trans_le (one_mul _).ge

/-- The action of a gauge transformation on square-integrable pairs. -/
def turnLp (g : boundedGaugeGroup T) :
    Lp PairSpace 2 T.volume ≃ₗᵢ[ℝ] Lp PairSpace 2 T.volume :=
  LinearIsometryEquiv.ofSurjective
    ⟨(fieldMulL T.volume _ (memLp_top_turnPair g)).toLinearMap, fun f => by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg _ (eLpNorm_congr_norm_ae ?_)
      filter_upwards [coeFn_fieldMulL (memLp_top_turnPair g) f] with x hx
      exact (congrArg norm hx).trans (norm_turnPair_apply (g.1 x) (f x))⟩ fun f =>
    ⟨fieldMulL T.volume _ (memLp_top_turnPair g⁻¹) f, Lp.ext <| by
      filter_upwards [coeFn_fieldMulL (memLp_top_turnPair g)
        (fieldMulL T.volume _ (memLp_top_turnPair g⁻¹) f),
        coeFn_fieldMulL (memLp_top_turnPair g⁻¹) f] with x h1 h2
      refine h1.trans ?_
      rw [h2]
      exact turnPair_turnPair_inv _ _⟩

theorem coeFn_turnLp (g : boundedGaugeGroup T) (f : Lp PairSpace 2 T.volume) :
    turnLp g f =ᵐ[T.volume] fun x => turnPair (g.1 x) (f x) :=
  coeFn_fieldMulL (memLp_top_turnPair g) f

/-- Gauge transformations act on pairs of class `L²_1`. -/
theorem exists_isJetField (S : SpincBundle T) (g : boundedGaugeGroup T) :
    ∃ C, MetricBundle.IsJetField S.pairs S.pairs (fun x => turnPair (g.1 x)) C := by
  obtain ⟨D, hD⟩ := g.2.2
  have h1 (x : M) : ‖turnPair (g.1 x)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
      (norm_turnPair_apply (g.1 x) p).trans_le (one_mul _).ge
  refine ⟨1 + D.toNNReal, ?_, le_self_add, fun hw => ?_, fun x => ?_, fun {w} x hw => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 le_self_add)
  · obtain ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 hw
    exact MetricBundle.isSmooth_prod.2 ⟨h2,
      S.isParallelPairing_phase.isSmooth (MetricBundle.isSmooth_trivial.2 g.2.1) h3⟩
  · exact (h1 x).trans (mod_cast le_self_add)
  · set a := gaugeForm T (fun y => (g.1 y : ℂ)) x
    set q : PairSpace := toLp 2 (0, phase (Complex.I * g.1 x) (w x).snd)
    have h2 : S.pairs.gradient (fun y => turnPair (g.1 y) (w y)) x =
        (toLp 2 fun i => turnPair (g.1 x) (S.pairs.gradient w x i)) + toLp 2 fun i => a i • q :=
      PiLp.ext fun i => deriv_turnPair g (hw.isDiffAt x) i
    have h3 : ‖(toLp 2 fun i => turnPair (g.1 x) (S.pairs.gradient w x i) :
        PiLp 2 fun _ : Fin 4 => PairSpace)‖ = ‖S.pairs.gradient w x‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp only [norm_turnPair_apply]
    have h4 : ‖(toLp 2 fun i => a i • q : PiLp 2 fun _ : Fin 4 => PairSpace)‖ = ‖a‖ * ‖q‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [PiLp.toLp_apply, norm_smul, mul_pow]
    have h5 : ‖q‖ ≤ ‖w x‖ := by
      rw [norm_toLp_snd, norm_phase, norm_mul, Complex.norm_I, Circle.norm_coe, mul_one, mul_one]
      exact WithLp.norm_snd_le _ (w x)
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h6 : ‖a‖ * ‖q‖ ≤ D.toNNReal * ‖w x‖ :=
      mul_le_mul ((hD x).trans (Real.le_coe_toNNReal D)) h5 (norm_nonneg _) (NNReal.coe_nonneg _)
    rw [h3, h4, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul, mul_add]
    linarith [norm_nonneg (w x),
      mul_nonneg (NNReal.coe_nonneg D.toNNReal) (norm_nonneg (S.pairs.gradient w x))]

variable [BoundarylessManifold I M] [T2Space M]

private theorem exists_turnJets (S : SpincBundle T) (g : boundedGaugeGroup T) :
    ∃ Φ : S.pairs.jets ≃L[ℝ] S.pairs.jets,
      (∀ (J : S.pairs.jets) w, S.pairs.IsJet J.1 w →
        S.pairs.IsJet (Φ J).1 fun x => turnPair (g.1 x) (w x)) ∧
      (∀ (J : S.pairs.jets) w, S.pairs.IsJet J.1 w →
        S.pairs.IsJet (Φ.symm J).1 fun x => turnPair (g⁻¹.1 x) (w x)) := by
  obtain ⟨C, hC⟩ := exists_isJetField S g
  obtain ⟨C', hC'⟩ := exists_isJetField S g⁻¹
  obtain ⟨Φ, -, -, h1, h2, -⟩ := hC.exists_jetEquiv hC' (fun x p => turnPair_inv_turnPair _ p)
    fun x p => turnPair_turnPair_inv _ p
  exact ⟨Φ, h1, h2⟩

variable (S) in
/-- The action of a gauge transformation on the pairs of class `L²_1`. -/
def turnJets (g : boundedGaugeGroup T) : S.pairs.jets ≃L[ℝ] S.pairs.jets :=
  (exists_turnJets S g).choose

/-- The transform of a jet is the jet of the transform. -/
theorem isJet_turnJets (g : boundedGaugeGroup T) {J : S.pairs.jets} {w : M → PairSpace}
    (h : S.pairs.IsJet J.1 w) :
    S.pairs.IsJet (turnJets S g J).1 fun x => turnPair (g.1 x) (w x) :=
  (exists_turnJets S g).choose_spec.1 J w h

/-- The inverse action is that of the inverse transformation. -/
theorem isJet_turnJets_symm (g : boundedGaugeGroup T) {J : S.pairs.jets} {w : M → PairSpace}
    (h : S.pairs.IsJet J.1 w) :
    S.pairs.IsJet ((turnJets S g).symm J).1 fun x => turnPair (g⁻¹.1 x) (w x) :=
  (exists_turnJets S g).choose_spec.2 J w h

end FurtherProofs.MonopoleKnot
