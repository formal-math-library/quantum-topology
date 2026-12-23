/-
The kernel of the adjoint of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Green

/-!
# The kernel of the adjoint of the deformation operator

The adjoint of the deformation operator acts on the pairs of a section `f` and a self-dual two-form
`φ`.  On its kernel the covariant derivative of `f` is the image of `φ`, up to the sign, and its
norm is an integral of the self-dual part of the curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.gradient_add_sum_adjoint_eq`: the two parts of the
  adjoint.
* `FurtherProofs.InstantonKnot.MetricBundle.integral_norm_sq_gradient_eq`: the norm of the
  covariant derivative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.selfDual_curvatureMap_between`: the self-dual part
  of the curvature for the bundle between two connections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {x : M}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- The inclusion of sections in the pairs is parallel. -/
theorem exists_isParallel_single (F : MetricBundle T V) :
    ∃ L : V →L[ℝ] PiLp 2 fun _ : Fin 4 => V, IsParallel F F.values (L : V →ₗ[ℝ] _) ∧
      ∀ v, L v = WithLp.toLp 2 (Pi.single 0 v) := by
  set L : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] V := PiLp.proj 2 (fun _ : Fin 4 => V) 0 with hL0
  have hL : IsParallel F.values F L := F.isParallel_values_proj
  refine ⟨ContinuousLinearMap.adjoint L, hL.adjoint, fun v => ext_inner_right ℝ fun u => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single 0]
  · simp [hL0]
  · intro m _ hm
    simp [hm]
  · simp

variable {w : M → PiLp 2 fun _ : Fin 4 => V}

/-- The self-dual part of a smooth pair is smooth. -/
theorem isSmooth_sub_single (hw : F.values.IsSmooth w) :
    F.values.IsSmooth fun y => w y - WithLp.toLp 2 (Pi.single 0 (w y 0)) := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  have hf : F.IsSmooth fun y => w y 0 := F.isParallel_values_proj.isSmooth hw
  simpa only [ContinuousLinearMap.coe_coe, hL'] using hw.sub (hL.isSmooth hf)

/-- **The two parts of the adjoint** of the deformation operator. -/
theorem gradient_add_sum_adjoint_eq (hw : F.values.IsSmooth w) (x : M) :
    F.gradient (fun y => w y 0) x + ∑ i, ContinuousLinearMap.adjoint (valueSymbol V i)
      (F.values.deriv i (fun y => w y - WithLp.toLp 2 (Pi.single 0 (w y 0))) x) =
        ∑ i, ContinuousLinearMap.adjoint (valueSymbol V i) (F.values.deriv i w x) := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  have hf : F.IsSmooth fun y => w y 0 := F.isParallel_values_proj.isSmooth hw
  have h1 (i : Fin 4) := deriv_sub (i := i) (hw.isDiffAt x) ((hL.isSmooth hf).isDiffAt x)
  have h2 := hL.deriv (hf.isDiffAt x)
  simp only [ContinuousLinearMap.coe_coe, hL'] at h1 h2
  simp only [h1, h2, map_sub, Finset.sum_sub_distrib]
  rw [add_sub_left_comm, add_eq_left, sub_eq_zero]
  refine ext_inner_right ℝ fun a => ?_
  rw [sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single 0]
  · fin_cases i <;> simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four]
  · intro m _ hm
    simp [hm]
  · simp

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]

/-- **The norm of the covariant derivative** of the first component of a pair in the kernel of the
adjoint of the deformation operator. -/
theorem integral_norm_sq_gradient_eq (hw : F.values.IsSmooth w)
    (h0 : ∀ x, ∑ i, ContinuousLinearMap.adjoint (valueSymbol V i) (F.values.deriv i w x) = 0) :
    ∫ x, ‖F.gradient (fun y => w y 0) x‖ ^ 2 ∂T.volume =
      ∫ x, ∑ m : Fin 3, ⟪PropertyP.selfDual (fun i j => F.curvatureMap i j x (w x 0)) m,
        w x m.succ⟫ ∂T.volume := by
  have hf : F.IsSmooth fun y => w y 0 := F.isParallel_values_proj.isSmooth hw
  have h1 := F.isParallelSymbol_valueSymbol.integral_inner (isSmooth_gradient hf)
    (isSmooth_sub_single hw) (.inl (HasCompactSupport.of_compactSpace _))
  have h2 (x : M) := eq_neg_of_add_eq_zero_right ((gradient_add_sum_adjoint_eq hw x).trans (h0 x))
  simp only [h2, inner_neg_right, integral_neg, neg_neg, real_inner_self_eq_norm_sq] at h1
  rw [← h1]
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [sum_valueSymbol_deriv_succ, extDeriv_gradient (hf.isSmoothAt x)]
  simp [PropertyP.selfDual]

end MetricBundle

namespace QuaternionBundle

variable [BoundarylessManifold I M] {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The self-dual part of the curvature of the bundle between two connections. -/
theorem selfDual_curvatureMap_between (hA : F.IsConnection A) (hB : F.IsConnection B) (x : M)
    (p : ℍ[ℝ]) (m : Fin 3) :
    PropertyP.selfDual (fun i j => (F.between hA hB).curvatureMap i j x p) m =
      F.selfDualCurvature A m x * p - p * F.selfDualCurvature B m x := by
  simp only [PropertyP.selfDual, selfDualCurvature, curvatureMap_between, add_mul, mul_add]
  abel

end QuaternionBundle

end FurtherProofs.InstantonKnot
