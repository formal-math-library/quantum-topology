/-
The curvature terms in the formula of Weitzenböck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Kato
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.ValueCurvature

/-!
# The curvature term in the formula of Weitzenböck

A bound of the curvature term bounds the derivatives of the sections with compact support by their
images under an operator of Dirac type.  For the adjoint of the operator `(d*, d⁺)` with values in a
bundle the curvature term consists of the self-dual part of the curvature of the bundle and of the
curvature of the manifold.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.sum_inner_values_eq`: the curvature term on the values
  of the deformation operator.
* `FurtherProofs.InstantonKnot.MetricBundle.sum_inner_values_le`: a bound.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.integral_norm_gradient_sq_le`: the inequality of
  Weitzenböck.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- On the values of the operator only the self-dual part of a two-form acts. -/
theorem sum_inner_adjoint_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (w : PiLp 2 fun _ : Fin 4 => V)
    {c : Fin 4 → Fin 4 → PiLp 2 fun _ : Fin 4 => V} (hc : ∀ i j, c i j = -c j i) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (c j i)⟫ =
        -2 * ∑ m : Fin 3, ⟪w, valueSymbol V m.succ (PropertyP.selfDual c m)⟫ := by
  have h0 (i) : c i i = 0 := by
    have h : (2 : ℝ) • c i i = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hc i i]
      exact neg_add_cancel _
    simpa using h
  simp only [Fin.sum_univ_succ, adjoint_valueSymbol_succ, valueSymbol_zero,
    ContinuousLinearMap.adjoint_id, PropertyP.selfDual, h0]
  simp [PiLp.inner_apply, Fin.sum_univ_four, valueSymbol_apply, symbolMatrix, hc 1 0, hc 2 0,
    hc 3 0, hc 2 1, hc 3 1, hc 3 2, inner_add_right]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The trivial bundle is flat in all gauges. -/
theorem gaugeCurvature_trivial {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i j : Fin n) (p : V) : (trivial T V).gaugeCurvature k i j x p = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ((trivial T V).sum_turn_curvatureMap hk i j p).symm.trans ?_
  simp [curvatureMap_trivial]

variable {T : MetricFrame I M 4} (F : MetricBundle T V) {x : M}

/-- **The curvature term on the values of the deformation operator**: the self-dual part of the
curvature of the bundle, and the curvature of the manifold. -/
theorem sum_inner_values_eq {k : T.Index} (hk : x ∈ T.source k) (w : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (F.values.curvatureMap j i x w)⟫ =
    -2 * ∑ m : Fin 3, ⟪w, valueSymbol V m.succ
      (mapForm 4 (PropertyP.selfDual (F.curvatureMap · · x) m : V →L[ℝ] V).toLinearMap w)⟫ +
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) (F.values.turn k x w),
      (-ContinuousLinearMap.adjoint (valueSymbol V i))
        ((trivial T V).values.gaugeCurvature k j i x (F.values.turn k x w))⟫ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := F.isParallelSymbol_valueSymbol.adjoint
  set p := F.values.turn k x w with hp
  let c (j i : Fin 4) : PiLp 2 fun _ : Fin 4 => V :=
    mapForm 4 (F.curvatureMap j i x : V →ₗ[ℝ] V) w
  let d (j i : Fin 4) : PiLp 2 fun _ : Fin 4 => V :=
    mapForm 4 (F.gaugeCurvature k j i x : V →ₗ[ℝ] V) p
  have hK (j i : Fin 4) : F.values.gaugeCurvature k j i x p =
      d j i + (trivial T V).values.gaugeCurvature k j i x p := by
    ext m : 1
    rw [F.values_gaugeCurvature_apply hk, (trivial T V).values_gaugeCurvature_apply hk,
      PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, F.forms_gaugeCurvature_apply hk,
      (trivial T V).forms_gaugeCurvature_apply hk, gaugeCurvature_trivial hk, zero_add]
    simp only [d, mapForm_apply, ContinuousLinearMap.coe_coe]
    abel
  have hd (a b : Fin 4) :
      d a b = ∑ j, ∑ i, (T.turn k x a j * T.turn k x b i) • F.values.turn k x (c j i) := by
    ext m : 1
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, F.values_turn_apply, c, d,
      mapForm_apply, hp, ContinuousLinearMap.coe_coe, map_sum, map_smul,
      ← F.sum_turn_curvatureMap hk, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  have hc (i j : Fin 4) : c i j = -c j i := PiLp.ext fun m => by
    simp only [c, mapForm_apply, PiLp.neg_apply, ContinuousLinearMap.coe_coe]
    rw [F.curvatureMap_swap, neg_apply]
  rw [h.sum_inner_curvatureMap hk]
  simp only [← hp, hK, map_add (-ContinuousLinearMap.adjoint (valueSymbol V _)), inner_add_right,
    Finset.sum_add_distrib]
  rw [← h.sum_inner_turn hk w (c := c) hd, sum_inner_adjoint_eq w hc]
  refine congrArg (-2 * · + _) (Finset.sum_congr rfl fun m _ =>
    congrArg (⟪w, valueSymbol V m.succ ·⟫) (PiLp.ext fun l => ?_))
  simp [PropertyP.selfDual, c]

/-- **The curvature term on the values of the deformation operator** is bounded by the self-dual
part of the curvature of the bundle and by the curvature of the manifold. -/
theorem sum_inner_values_le {R : ℝ} (hR : ∀ i j, ‖(trivial T V).values.curvatureMap i j x‖ ≤ R)
    (w : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (F.values.curvatureMap j i x w)⟫ ≤
    (2 * ∑ m : Fin 3, ‖PropertyP.selfDual (F.curvatureMap · · x) m‖ + 16 * R) * ‖w‖ ^ 2 := by
  have hk := T.mem_source_index x
  set k := T.index x
  have h := (trivial T V).isParallelSymbol_valueSymbol.adjoint
  have hγ := (isDiracSymbol_valueSymbol (V := V)).adjoint.norm_map
  obtain ⟨v, hv⟩ := ((trivial T V).values.turn k x).surjective (F.values.turn k x w)
  have hvw : ‖v‖ = ‖w‖ := by
    rw [← ((trivial T V).values.turn k x).norm_map v, hv, LinearIsometryEquiv.norm_map]
  rw [F.sum_inner_values_eq hk, ← hv, ← h.sum_inner_curvatureMap hk, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc, Finset.sum_mul, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) two_pos.le
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [isDiracSymbol_valueSymbol.norm_map, pow_two, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_mapForm_le _ w) (norm_nonneg w)
  · refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      (real_inner_le_norm _ _).trans (?_ : _ ≤ R * ‖w‖ ^ 2)).trans_eq (by simp; ring)
    rw [hγ, hγ, hvw, pow_two, mul_left_comm, ← hvw]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hR j i) (norm_nonneg v))) (norm_nonneg v)

end MetricBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The inequality of Weitzenböck** for sections with compact support, with a bound of the
curvature term by a function. -/
theorem IsParallelSymbol.integral_norm_gradient_sq_le {n : ℕ} {T : MetricFrame I M n}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
    (h : IsParallelSymbol F F' γ) (hγ : PropertyP.IsDiracSymbol γ) {u : M → V} (hu : F.IsSmooth u)
    (hK : HasCompactSupport u) {c : M → ℝ} (hc : Continuous c)
    (hcu : ∀ x, ∑ j, ∑ i, ⟪γ j (u x), γ i (F.curvatureMap j i x (u x))⟫ ≤ 2 * c x * ‖u x‖ ^ 2) :
    ∫ x, ‖F.gradient u x‖ ^ 2 ∂T.volume ≤
      ∫ x, ‖∑ i, γ i (F.deriv i u x)‖ ^ 2 ∂T.volume + ∫ x, c x * ‖u x‖ ^ 2 ∂T.volume := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi {f : M → ℝ} (hf : Continuous f) (h0 : ∀ x, u x = 0 → f x = 0) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (hK.mono fun x hx h => hx (h0 x h))
  have h1 := h.integral_norm_sq hγ hu hK
  have h2 := MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_gradient hu)
  have h3 := (((isParallelSymbol_iff.1 h.adjoint).comp (isParallelSymbol_iff.1 h).forms).isSmooth
    (h2.sub (F.isParallel_swapForm.isSmooth h2))).neg
  have h4 : F.IsSmooth fun x => ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x)) := by
    refine (congrArg F.IsSmooth (funext fun x => ?_)).mp h3
    simp [MetricBundle.extDeriv]
  have h5 := integral_mono (hi (hu.contMDiff_inner h4).continuous fun x h => by simp [h])
    ((hi (hc.mul hu.contMDiff_norm_sq.continuous) fun x h => by simp [h]).const_mul 2)
    fun x => by
    simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right,
      F.extDeriv_gradient (hu.isSmoothAt x)]
    exact (hcu x).trans_eq (mul_assoc _ _ _)
  simp only [integral_const_mul, Pi.mul_apply] at h5
  linarith

end FurtherProofs.InstantonKnot
