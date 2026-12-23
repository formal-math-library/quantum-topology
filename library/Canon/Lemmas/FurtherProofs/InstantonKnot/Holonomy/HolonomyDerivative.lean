/-
The derivative of a function of holonomies along a path of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebTimeCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopPeriod

/-!
# The derivative of a function of holonomies

An invariant function of the holonomies around the loops of a system changes along a path of
connections by the pairing of the velocity with the gradients along the loops, cut off smoothly to
one period.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.hasDerivAt_holonomy`: for one parameter of the loops.
* `FurtherProofs.InstantonKnot.LoopSystem.hasDerivAt_integral_holonomy`: for an average over the
  parameters.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) {f : (ι → ℍ[ℝ]) → ℝ} {ψ : Plane → ℝ} {t : ℝ} {y : Plane}
  {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
private theorem isSmoothFamily (hA : F.IsConnectionPath A) : F.forms.IsSmoothFamily univ A :=
  fun k => (hA.isSmooth k).mono fun _ hz => hz.2

/-- **The derivative of a holonomy** along a path of connections. -/
theorem hasDerivAt_holonomy_apply (hA : F.IsConnectionPath A) (j : ι) (y : Plane) (r : ℝ) :
    HasDerivAt (fun r => S.holonomy (A r) y j) (-(S.holonomy (A r) y j *
      ∫ t in (0 : ℝ)..2 * Real.pi,
        S.carried j (A r) (fun x => deriv (fun r => A r x) r) (t, y))) r := by
  set c : ℝ := 2 * Real.pi
  let b (r s : ℝ) : ℍ[ℝ] := c • S.form j (A r) (c * s, y)
  have hb (r : ℝ) : PropertyP.IsImaginaryPath (b r) := by
    have h1 := S.isImaginaryPath_form j (hA.isConnection r) y
    exact ⟨(h1.continuous.comp (continuous_const.mul continuous_id)).const_smul c, fun s => by
      rw [Quaternion.re_smul, S.re_form j (hA.isConnection r).2, smul_zero]⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2 :=
    ((S.contDiff_form j (isSmoothFamily hA)).comp (f := fun p : ℝ × ℝ => (p.1, (c * p.2, y)))
      (by fun_prop)).const_smul c
  have h2 (r s : ℝ) : PropertyP.transport (b r) s =
      PropertyP.transport (fun s => S.form j (A r) (s, y)) (c * s) :=
    PathSpace.transport_comp_mul (S.isImaginaryPath_form j (hA.isConnection r) y) c s
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun p : ℝ × ℝ => b p.1 p.2) (r, s) :=
    fun s _ => (h1.of_le (by simp)).contDiffAt
  have h4 := ((PropertyP.contDiffAt_transport 1 (.of_forall hb) h3).differentiableAt
    (by simp)).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, PropertyP.fderiv_transport (.of_forall hb) h3,
    PropertyP.transportDeriv] at h4
  simp only [h2, mul_one] at h4
  refine (h4.const_mul (S.monodromy j y)).congr_deriv ?_
  rw [mul_neg, ← mul_assoc, holonomy]
  congr 2
  have h5 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => S.carried j (A r) (fun x => deriv (fun r => A r x) r) (t, y)) c
  rw [mul_zero, mul_one, ← intervalIntegral.integral_smul] at h5
  rw [← h5]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h6 : fderiv ℝ (fun r => b r s) r 1 =
      c • S.form j (fun x => deriv (fun r => A r x) r) (c * s, y) :=
    fderiv_apply_one_eq_deriv.trans
      ((S.hasDerivAt_form j (isSmoothFamily hA) (c * s, y) r).const_smul c).deriv
  simp only [PropertyP.dressed, h6, h2, mul_smul_comm, smul_mul_assoc]
  rfl

/-- The holonomies are smooth in the parameter of a path and in the loop. -/
theorem contDiff_holonomy [Fintype ι] (hA : F.IsConnectionPath A) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => S.holonomy (A z.1) z.2 := by
  refine contDiff_pi.2 fun j => ?_
  have h1 : ContDiff ℝ ∞ PathSpace.turn :=
    contDiff_infty.2 fun m => (PathSpace.hasBoundedDerivs_turn m).contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℝ × Plane => S.path j (A z.1) (2 * Real.pi, z.2) :=
    (S.contDiff_path j (isSmoothFamily hA)).comp
      (f := fun z : ℝ × Plane => (z.1, (2 * Real.pi, z.2))) (by fun_prop)
  have h3 : (fun z : ℝ × Plane => S.holonomy (A z.1) z.2 j) = fun z : ℝ × Plane =>
      S.monodromy j z.2 * (S.path j (A z.1) (2 * Real.pi, z.2)).turn := funext fun z =>
    congrArg (S.monodromy j z.2 * ·)
      (S.transport_path j (hA.isConnection z.1) (2 * Real.pi, z.2)).symm
  rw [h3]
  exact ((S.contDiff_monodromy j).comp contDiff_snd).mul (h1.comp h2)

variable [DecidableEq ι]

/-- The pairing with the gradient along a loop, after one period. -/
theorem inner_field_add_two_pi (k : ι) {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (ht : t ∈ Icc (-S.width) (2 * Real.pi + S.width)) (hy : y ∈ S.core) :
    ⟪S.field f k A (t + 2 * Real.pi, y), S.form k a (t + 2 * Real.pi, y)⟫ =
      ⟪startWeight f k (S.holonomy A y), S.carried k A a (t, y)⟫ := by
  have hx : S.holonomy A y k * star (S.holonomy A y k) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, S.norm_holonomy k hA hy]
    simp
  have h1 : ⟪S.field f k A (t + 2 * Real.pi, y), S.form k a (t + 2 * Real.pi, y)⟫ =
      ⟪holonomyWeight f k (S.holonomy A y), S.carried k A a (t + 2 * Real.pi, y)⟫ := by
    rw [S.field_eq k hA, inner_mul_right_eq, inner_mul_left_eq, star_star, ← mul_assoc]
    rfl
  rw [h1, S.carried_add_two_pi k hA ht hy, holonomyWeight, inner_mul_right_eq, inner_mul_left_eq,
    star_star]
  congr 1
  generalize S.holonomy A y k = x at *
  generalize S.carried k A a (t, y) = v
  calc x * (star x * v * x * star x) = x * star x * v * (x * star x) := by noncomm_ring
    _ = v := by rw [hx, one_mul, mul_one]

variable [Fintype ι]

/-- The derivative of a function of the holonomies as an integral over one period. -/
private theorem hasDerivAt_comp_holonomy (hf : ContDiff ℝ ∞ f) (hA : F.IsConnectionPath A)
    (y : Plane) (r : ℝ) :
    HasDerivAt (fun r => f (S.holonomy (A r) y)) (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ k, ⟪startWeight f k (S.holonomy (A r) y),
        S.carried k (A r) (fun x => deriv (fun r => A r x) r) (t, y)⟫) r := by
  have hr := hA.isConnection r
  have ha : F.IsConnection fun x => deriv (fun r => A r x) r := hA.velocity.isConnection r
  refine ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_pi.2 fun j => S.hasDerivAt_holonomy_apply hA j y r)).congr_deriv ?_
  set a := fun x => deriv (fun r => A r x) r
  have hi (k : ι) : IntervalIntegrable (fun t => S.carried k (A r) a (t, y)) volume 0
      (2 * Real.pi) := (S.continuous_carried k hr ha.1 y).intervalIntegrable _ _
  have hre (k : ι) : (∫ t in (0 : ℝ)..2 * Real.pi, S.carried k (A r) a (t, y)).re = 0 := by
    rw [← PropertyP.realPart_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi k)]
    simp [PropertyP.realPart_apply, S.re_carried k hr ha]
  rw [intervalIntegral.integral_finsetSum fun k _ => (continuous_const.inner
    (S.continuous_carried k hr ha.1 y)).intervalIntegrable _ _,
    ← Finset.univ_sum_single fun j => -(S.holonomy (A r) y j * _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Eq.trans ?_ ((innerSL ℝ (startWeight f k (S.holonomy (A r) y))).intervalIntegral_comp_comm
    (hi k)).symm
  rw [innerSL_apply_apply, inner_startWeight f k _ (hre k), Pi.single_neg, map_neg]

variable (hf : ContDiff ℝ ∞ f)
  (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)

include hf hinv

/-- **The derivative of a function of the holonomies** is the pairing with the gradients along the
loops. -/
theorem hasDerivAt_holonomy (hA : F.IsConnectionPath A) (hy : y ∈ S.core) (r : ℝ) :
    HasDerivAt (fun r => f (S.holonomy (A r) y))
      (∫ t, GaugeAnalysis.timeCut S.width (t - 2 * Real.pi) * ∑ k, ⟪S.field f k (A r) (t, y),
        S.form k (fun x => deriv (fun r => A r x) r) (t, y)⟫) r := by
  have hr := hA.isConnection r
  have ha : F.IsConnection fun x => deriv (fun r => A r x) r := hA.velocity.isConnection r
  refine (S.hasDerivAt_comp_holonomy hf hA y r).congr_deriv ?_
  set a := fun x => deriv (fun r => A r x) r
  have hc : Continuous fun t => ∑ k, ⟪startWeight f k (S.holonomy (A r) y),
      S.carried k (A r) a (t, y)⟫ :=
    continuous_finsetSum _ fun k _ => continuous_const.inner (S.continuous_carried k hr ha.1 y)
  rw [← GaugeAnalysis.integral_timeCut_mul S.width_pos S.width_le hc.continuousOn fun t ht => ?_]
  · refine Eq.trans ?_ (integral_add_right_eq_self (fun t => GaugeAnalysis.timeCut S.width
      (t - 2 * Real.pi) * ∑ k, ⟪S.field f k (A r) (t, y), S.form k a (t, y)⟫) (2 * Real.pi))
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo (-S.width) (2 * Real.pi + S.width)
    · simp only [add_sub_cancel_right, S.inner_field_add_two_pi _ hr (Ioo_subset_Icc_self ht) hy]
    · simp only [add_sub_cancel_right, GaugeAnalysis.timeCut_eq_zero S.width_pos ht, zero_mul]
  · have ht' : t ∈ Icc (-S.width) (2 * Real.pi + S.width) :=
      ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    obtain hι | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty ι
    · simp
    have h1 := sum_inner_startWeight_conj hf hinv (fun k => S.norm_holonomy k hr hy)
      (S.re_carried k₀ hr ha (t, y))
    have h2 (k : ι) := S.carried_eq_carried k k₀ hr ha.1 ht hy
    simp only [S.carried_add_two_pi _ hr ht' hy]
    exact (Finset.sum_congr rfl fun k _ => by rw [h2 k]).trans
      (h1.trans (Finset.sum_congr rfl fun k _ => by rw [h2 k]))

/-- **The derivative of an average of a function of the holonomies.** -/
theorem hasDerivAt_integral_holonomy (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ S.core) (hA : F.IsConnectionPath A) (r : ℝ) :
    HasDerivAt (fun r => ∫ y, ψ y * f (S.holonomy (A r) y))
      (∑ k, ∫ p : ℝ × Plane, (GaugeAnalysis.timeCut S.width (p.1 - 2 * Real.pi) * ψ p.2) *
        ⟪S.field f k (A r) p, S.form k (fun x => deriv (fun r => A r x) r) p⟫) r := by
  have h0 {y : Plane} (hy : y ∉ tsupport ψ) : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have h1 : ContDiff ℝ ∞ fun z : ℝ × Plane => ψ z.2 * f (S.holonomy (A z.1) z.2) :=
    (hψ.comp contDiff_snd).mul (hf.comp (S.contDiff_holonomy hA))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Plane => ψ z.2 * f (S.holonomy (A z.1) z.2) :=
    h1.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have h3 := (hasFDerivAt_integral_of_compact (μ := volume) isOpen_univ h2.contMDiffOn hψc
    (fun r y hy => by rw [h0 hy, zero_mul]) (mem_univ r)).differentiableAt.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, fderiv_integral_of_compact isOpen_univ h2.contMDiffOn hψc
    (fun r y hy => by rw [h0 hy, zero_mul]) (mem_univ r)] at h3
  refine h3.congr_deriv ?_
  have ha : F.IsConnection fun x => deriv (fun r => A r x) r := hA.velocity.isConnection r
  set a := fun x => deriv (fun r => A r x) r
  have h4 (k : ι) : Continuous fun p : ℝ × Plane => (GaugeAnalysis.timeCut S.width
      (p.1 - 2 * Real.pi) * ψ p.2) * ⟪S.field f k (A r) p, S.form k a p⟫ := by
    have h5 : Continuous (S.field f k (A r)) :=
      ((S.contDiff_field k hf ((hA.isConnection r).1.isSmoothFamily (P := ℝ) (U := univ))).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).continuous
    have h6 : Continuous (S.form k a) := (S.contDiff_form_const k ha.1).continuous
    have h7 := (GaugeAnalysis.contDiff_timeCut S.width).continuous
    have h8 := hψ.continuous
    fun_prop
  have h6 (k : ι) : Integrable fun p : ℝ × Plane => (GaugeAnalysis.timeCut S.width
      (p.1 - 2 * Real.pi) * ψ p.2) * ⟪S.field f k (A r) p, S.form k a p⟫ := by
    refine (h4 k).integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((isCompact_Icc (a := 2 * Real.pi - S.width) (b := 4 * Real.pi + S.width)).prod hψc)
        fun p hp => ?_)
    by_cases hy : p.2 ∈ tsupport ψ
    · rw [GaugeAnalysis.timeCut_eq_zero S.width_pos fun h => hp ⟨⟨?_, ?_⟩, hy⟩, zero_mul, zero_mul]
      · linarith [h.1]
      · linarith [h.2]
    · rw [h0 hy, mul_zero, zero_mul]
  rw [← integral_finsetSum _ fun k _ => h6 k, Measure.volume_eq_prod, integral_prod_symm]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [fderiv_apply_one_eq_deriv]
    by_cases hy : y ∈ tsupport ψ
    · rw [((S.hasDerivAt_holonomy hf hinv hA (hψS hy) r).const_mul (ψ y)).deriv,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
    · simp [h0 hy]
  · exact integrable_finsetSum _ fun k _ => h6 k

end FurtherProofs.InstantonKnot.LoopSystem
