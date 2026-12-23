/-
Isomorphisms of bundles carry flat connections to flat connections, for all metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RecentreCurvature

/-!
# Flat connections on isomorphic bundles

A connection is flat if and only if there are parallel sections near each point through each vector
of the fibre.  So an isomorphism of two bundles carries flat connections to flat connections, also
if it does not keep the metrics of the manifolds.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.covForm_comp`: covariant derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.curvature_eq_zero`: flat connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : N} {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : IsBundleMap F' F j U B b)
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include h

/-- **Covariant derivatives** of sections which are carried over. -/
theorem covForm_comp (hx : x ∈ j.source) {φ : M → ℍ[ℝ]} (hφ : F.IsDiffAt φ (j x)) :
    F'.covForm (fun y => formMap (B y) (U y).symm (A (j y)) + b y) (fun y => (U y).symm (φ (j y)))
      x = formMap (B x) (U x).symm (F.covForm A φ (j x)) := by
  have hU (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  ext i : 1
  simp only [covForm_apply, h.deriv_comp i hx hφ, formMap_apply_eq, PiLp.add_apply, Ring.lie_def,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, map_sub, map_sum,
    map_smul, hU, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  abel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold I M]
  [BoundarylessManifold I' N]

/-- **Flat connections** are carried to flat connections. -/
theorem curvature_eq_zero (hx : x ∈ j.source) (hA : F.IsConnection A)
    (h0 : ∀ᶠ y in 𝓝 (j x), ∀ i m, F.curvature A i m y = 0) (i m : Fin n) :
    F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  set A' : N → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun y => formMap (B y) (U y).symm (A (j y)) + b y
  have hA' : F'.forms.IsDiffAt A' x :=
    ((h.isSmoothAt_form hx (hA.1.isSmoothAt _)).add (h.isSmoothAt_shift hx)).isDiffAt
  refine eq_zero_of_forall_lie (re_curvature (fun y k => ?_) hA' i m) fun v => ?_
  · rw [PiLp.add_apply, Quaternion.re_add, h.re_eq_zero, add_zero, formMap_apply_eq,
      re_apply_of_map_mul fun p q => (U y).injective (by simp [h.map_mul])]
    exact re_sum_eq_zero fun l => by simp [hA.2]
  obtain ⟨f, hf, h1⟩ := MetricBundle.exists_gradient_eq_zero
    (F := (F.recentre hA.1).toMetricBundle) (x := j x) (h0.mono fun y hy i m =>
      ContinuousLinearMap.ext fun p => by
        rw [curvatureMap_apply, curvature_recentre hA, add_zero, hy, Ring.lie_def, zero_mul,
          mul_zero, sub_zero, zero_apply]) (U x v)
  have h2 : F'.covForm A' (fun y => (U y).symm (f (j y))) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(h.contMDiffAt hx).continuousAt.eventually h1, j.open_source.mem_nhds hx]
      with y hy hyj
    rw [gradient_recentre] at hy
    rw [h.covForm_comp hyj (MetricBundle.IsSmoothAt.isDiffAt (F := F.toMetricBundle) hy.1), hy.2,
      map_zero, Pi.zero_apply]
  have h3 := covExtDeriv_covForm hA' (h.isSmoothAt_comp hx h1.self_of_nhds.1) i m
  rw [hf, LinearIsometryEquiv.symm_apply_apply] at h3
  have h4 (i : Fin n) : F'.forms.deriv i (F'.covForm A' fun y => (U y).symm (f (j y))) x = 0 :=
    MetricBundle.deriv_eq_zero_of_notMem_tsupport i (notMem_tsupport_iff_eventuallyEq.2 h2)
  rw [← h3, covExtDeriv, MetricBundle.extDeriv, h2.eq_of_nhds]
  simp [h4, Ring.lie_def]

end FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap
