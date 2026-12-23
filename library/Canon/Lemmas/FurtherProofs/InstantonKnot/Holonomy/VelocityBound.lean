/-
Bounds for the derivatives of functions of holonomies.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopConstant

/-!
# The size of the derivatives of functions of holonomies

Parallel transports are unit quaternions.  So the derivative of a function of holonomies along a
line of connections is at most a multiple of the integrals of the length of the direction over the
loops.  The factor depends only on the loops and the function, not on the bundle.

## Main result

* `FurtherProofs.InstantonKnot.LoopSystem.abs_deriv_holonomy_le`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) {C : ℝ≥0}
  {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {y : Plane}

/-- The values of a one-form on the velocities of a loop are bounded by its length. -/
theorem norm_form_le {j : ι} (hC : HasLoopBound T (S.loop j) (2 * Real.pi) C)
    (a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (ht : t ∈ Icc 0 (2 * Real.pi)) (hy : y ∈ S.core) :
    ‖S.form j a (t, y)‖ ≤ 3 * C * ‖a (S.loop j (t, y))‖ := by
  obtain ⟨c, hc, hcC⟩ := hC.exists_mfderiv_eq (t, y)
    ⟨ht, mem_closedBall_zero_iff.2 (S.norm_lt hy).le⟩ (1, 0)
  have h1 : (fun _ i => T.coeff i (S.loop j (t, y)) (velocity I (S.loop j) (t, y)) :
      Matrix (Fin 3) (Fin 3) ℝ) = fun _ i => c i := T.eq_of_sum_smul_frame_eq fun _ =>
    (T.sum_coeff_smul _ _).trans hc
  have h2 (i : Fin 3) : T.coeff i (S.loop j (t, y)) (velocity I (S.loop j) (t, y)) = c i :=
    congrFun (congrFun h1 i) i
  rw [form, S.bump_eq_one ⟨by linarith [ht.1, S.width_pos],
    by linarith [ht.2, S.width_pos, Real.pi_pos]⟩ hy, one_smul, LoopGauge.along_apply]
  simp only [h2]
  have h3 (i : Fin 3) : ‖c i • (S.gauge j).turn (t, y) (a (S.loop j (t, y)) i)‖ ≤
      C * ‖a (S.loop j (t, y))‖ := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    refine mul_le_mul ((hcC i).trans_eq ?_) (PiLp.norm_apply_le _ i) (norm_nonneg _) C.2
    simp
  refine (norm_sum_le_of_le _ fun i _ => h3 i).trans_eq ?_
  simp [mul_assoc]

variable [Fintype ι]

/-- **The derivative of a function of the holonomies** along a line of connections is bounded by the
integrals of the length of the direction over the loops. -/
theorem abs_deriv_holonomy_le (hC : ∀ j, HasLoopBound T (S.loop j) (2 * Real.pi) C)
    {f : (ι → ℍ[ℝ]) → ℝ} (hf : Differentiable ℝ f) {B : ℝ}
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖fderiv ℝ f x‖ ≤ B) (ha : F.IsConnection a) (hb : F.IsConnection b)
    (hy : y ∈ S.core) : |deriv (fun s : ℝ => f (S.holonomy (a + s • b) y)) 0| ≤
      B * (3 * C * ∑ j, ∫ t in Icc 0 (2 * Real.pi), ‖b (S.loop j (t, y))‖) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp := ha.line hb
  have h0 := hp.isConnection 0
  have h1 (x : N) : deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  have h2 (j : ι) := S.hasDerivAt_holonomy_apply hp j y 0
  simp only [h1] at h2
  have h3 := (hf _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 h2)
  have h4 : ‖S.holonomy (a + (0 : ℝ) • b) y‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (S.norm_holonomy j h0 hy).le
  have h5 (j : ι) : 0 ≤ ∫ t in Icc 0 (2 * Real.pi), ‖b (S.loop j (t, y))‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [show deriv (fun s : ℝ => f (S.holonomy (a + s • b) y)) 0 = _ from h3.deriv,
    ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hB _ h4) _).trans
    (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg (fderiv ℝ f _)).trans (hB _ h4)))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => h5 j))).2 fun j => ?_
  rw [norm_neg, norm_mul, S.norm_holonomy j h0 hy, one_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  have h6 : Continuous fun t => ‖b (S.loop j (t, y))‖ := hb.1.continuous_norm.comp
    ((S.contMDiff_loop j).continuous.comp (Continuous.prodMk_left y))
  refine (norm_integral_le_of_norm_le (h6.const_mul (3 * C : ℝ)).integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => ?_))).trans ?_
  · exact ((S.isImaginaryPath_form j h0 y).norm_dressed _ t).trans_le
      (S.norm_form_le (hC j) b ht hy)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => h5 j) (Finset.mem_univ j))
      (by positivity)

end FurtherProofs.InstantonKnot.LoopSystem
