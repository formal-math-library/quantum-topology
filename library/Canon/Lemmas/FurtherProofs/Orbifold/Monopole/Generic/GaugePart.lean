/-
Sections of class `L²_1` which are orthogonal to the range of a Schrödinger operator.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Orthogonality to the range of a Schrödinger operator

In the direction of the gauge transformations the linearised monopole equation is the operator
`d^* d + |φ|²` on functions.  A section of class `L²_1` that is orthogonal to the range of such an
operator on smooth sections with compact support is covariantly constant, and it vanishes where the
potential is positive.  It is zero if the potential is positive somewhere on each component.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.jetGradient_eq_zero_of_integral`: the section is
  covariantly constant.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {K : F.jets} {w : M → V} {q : M → ℝ}

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] in
/-- The divergence of a form with compact support has compact support. -/
theorem hasCompactSupport_divergence {a : M → PiLp 2 fun _ : Fin n => V}
    (hc : HasCompactSupport a) : HasCompactSupport (F.divergence a) :=
  HasCompactSupport.intro hc fun x hx => Finset.sum_eq_zero fun i _ => by
    rw [deriv_eq_zero_of_notMem_tsupport i hx, PiLp.zero_apply]

omit [SigmaCompactSpace M] in
/-- **Integration by parts** for sections of class `L²_1`. -/
theorem inner_jetGradient (K : F.jets) {J : F.jets} (hJ : F.IsJet J.1 w) {D : Lp V 2 T.volume}
    (hD : D =ᵐ[T.volume] F.divergence (F.gradient w)) :
    ⟪F.jetGradient K, F.jetGradient J⟫ = -⟪F.jetValue K, D⟫ := by
  refine jets_induction (P := fun K => ⟪F.jetGradient K, F.jetGradient J⟫ = -⟪F.jetValue K, D⟫)
    (isClosed_eq (F.jetGradient.continuous.inner continuous_const)
      (F.jetValue.continuous.inner continuous_const).neg) (fun K v hv hK => ?_) K
  have h := F.integral_inner_divergence hK.isSmooth (isSmooth_gradient hJ.isSmooth) (.inl hv)
  have h1 : ⟪F.jetValue K, D⟫ = ∫ x, ⟪v x, F.divergence (F.gradient w) x⟫ ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK.fst_ae_eq, hD] with x h1 h2
    exact congrArg₂ (inner ℝ) h1 h2
  rw [h1, h, neg_neg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hK.snd_ae_eq, hJ.snd_ae_eq] with x h1 h2
  exact congrArg₂ (inner ℝ) h1 h2

omit [SigmaCompactSpace M] in
/-- **Sections orthogonal to the range of a Schrödinger operator** are covariantly constant and
vanish where the potential does not. -/
theorem jetGradient_eq_zero_of_integral (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {C : ℝ}
    (hqC : ∀ x, q x ≤ C) (h : ∀ w, F.IsSmooth w → HasCompactSupport w →
      ∫ x, ⟪F.jetValue K x, q x • w x - F.divergence (F.gradient w) x⟫ ∂T.volume = 0) :
    F.jetGradient K = 0 ∧ ∀ᵐ x ∂T.volume, q x ≠ 0 → F.jetValue K x = 0 := by
  have hm : MemLp (fun x => q x • ContinuousLinearMap.id ℝ V) ∞ T.volume :=
    memLp_top_of_bound (hq.aestronglyMeasurable.smul_const _) C (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_of_nonneg (hq0 x)]
      exact (mul_le_of_le_one_right (hq0 x) ContinuousLinearMap.norm_id_le).trans (hqC x))
  set Q := fieldMulL T.volume _ hm
  have hQ (f : Lp V 2 T.volume) : Q f =ᵐ[T.volume] fun x => q x • f x := coeFn_fieldMulL hm f
  have h1 (J : F.jets) :
      ⟪F.jetGradient K, F.jetGradient J⟫ = -⟪F.jetValue K, Q (F.jetValue J)⟫ := by
    refine jets_induction (P := fun J => ⟪F.jetGradient K, F.jetGradient J⟫ =
      -⟪F.jetValue K, Q (F.jetValue J)⟫) (isClosed_eq
        (continuous_const.inner F.jetGradient.continuous)
        (continuous_const.inner (Q.continuous.comp F.jetValue.continuous)).neg)
      (fun J w hw hJ => ?_) J
    have hd : F.IsSmooth (F.divergence (F.gradient w)) :=
      F.isParallel_traceForm.isSmooth (isSmooth_gradient (isSmooth_gradient hJ.isSmooth))
    have hD := (hd.memLp 2
      (hasCompactSupport_divergence (hasCompactSupport_gradient hw))).coeFn_toLp
    rw [inner_jetGradient K hJ hD, neg_inj, eq_comm, ← sub_eq_zero, ← inner_sub_right,
      ← h w hJ.isSmooth hw, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Q (F.jetValue J)) (MemLp.toLp _ _), hD, hQ (F.jetValue J),
      hJ.fst_ae_eq] with x h2 h3 h4 h5
    refine congrArg (inner ℝ (F.jetValue K x)) ?_
    rw [h2, Pi.sub_apply, h3, h4]
    exact congrArg (fun p => q x • p - _) h5
  have h2 : (fun x => ⟪F.jetValue K x, Q (F.jetValue K) x⟫) =ᵐ[T.volume]
      fun x => q x * ‖F.jetValue K x‖ ^ 2 := by
    filter_upwards [hQ (F.jetValue K)] with x h3
    rw [h3, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h3 := h1 K
  have h4 (x : M) : 0 ≤ q x * ‖F.jetValue K x‖ ^ 2 := mul_nonneg (hq0 x) (sq_nonneg _)
  have h5 := integral_nonneg (μ := T.volume) (f := fun x => q x * ‖F.jetValue K x‖ ^ 2) h4
  rw [real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae h2] at h3
  refine ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_), ?_⟩
  · linarith [sq_nonneg ‖F.jetGradient K‖]
  · have h6 := (integral_eq_zero_iff_of_nonneg (f := fun x => q x * ‖F.jetValue K x‖ ^ 2) h4
      ((integrable_congr h2).1 (L2.integrable_inner _ _))).1
        (by linarith [sq_nonneg ‖F.jetGradient K‖])
    filter_upwards [h6] with x hx hqx
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hx).resolve_left hqx))

end FurtherProofs.Orbifold.MetricBundle
