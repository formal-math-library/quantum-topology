/-
Parallel frames after rotations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Parallel frames after rotations

Frames of a manifold may be rotated at each point.  If they were parallel, then the connection in
the gauges stays zero.  So vectors and self-dual two-forms which the rotations fix are parallel.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_regauge`: derivatives of maps.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.hasPlaneFactor_regauge`: rotations of a
  plane.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.deriv_values_regauge`: self-dual two-forms.
-/

open scoped Manifold ContDiff MeasureTheory Matrix Topology
open Set Manifold

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section

variable {n : ℕ} {T : MetricFrame I M n} {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)

/-- The derivative of a map in rotated frames. -/
theorem derivMatrix_regauge {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] (T' : MetricFrame I' N n) (f : M → N) (x : M) :
    (T.regauge S hS hm).derivMatrix T' f x = S x * T.derivMatrix T' f x := by
  refine T'.eq_of_sum_smul_frame_eq (x := f x) fun i => ?_
  refine ((T.regauge S hS hm).mfderiv_frame_eq_sum T' f x i).symm.trans ?_
  rw [sum_mul_smul]
  refine (map_sum (mfderiv I I' f x) (fun j => S x i j • T.frame j x) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_smul (mfderiv I I' f x) (S x i j) (T.frame j x)).trans
    (congrArg (S x i j • ·) (T.mfderiv_frame_eq_sum T' f x j))

/-- The connection of parallel frames stays zero. -/
theorem IsParallel.connection_regauge [FiniteDimensional ℝ E] (hT : T.IsParallel) {k : T.Index}
    {x : M} (hk : x ∈ T.source k) (i : Fin n) : (T.regauge S hS hm).connection k i x = 0 := by
  ext j m
  refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  have h1 : (T.regauge S hS hm).leviCivita k a j m x = T.leviCivita k a j m x := by
    simp only [leviCivita, T.bracket_regauge hS hm]
  rw [h1, ← T.sum_turn_mul_connection]
  simp [hT.connection hk]

end

variable [FiniteDimensional ℝ E] {T : MetricFrame I M 4} {S : M → Matrix (Fin 4) (Fin 4) ℝ}
  (hT : T.IsParallel) (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)
include hT

/-- **Rotations in the plane of the first two vectors** keep the other two parallel. -/
theorem IsParallel.hasPlaneFactor_regauge
    (h : ∀ x i j, 2 ≤ j → S x j i = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) :
    (T.regauge S hS hm).HasPlaneFactor 0 := by
  have h1 {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j m : Fin 4) :
      (T.regauge S hS hm).connection k i x j m = 0 :=
    congrFun (congrFun (hT.connection_regauge hS hm hk i) j) m
  refine ⟨fun {k x} hk i j hj => ?_, fun hk i m j _ => h1 hk i j m, fun {k x} hk i j => ?_⟩
  · show (T.turn k x * (S x)ᵀ) i j = _
    rw [hT.turn hk, one_mul]
    exact h x i j hj
  · rw [(T.regauge S hS hm).riemann_eq_zero hk fun y hy i j l => h1 hy i j l]
    simp

/-- **Self-dual two-forms** which the rotations fix are parallel. -/
theorem IsParallel.deriv_values_regauge {c : PiLp 2 fun _ : Fin 4 => ℝ}
    (hc : ∀ x i, ∑ j, PropertyP.valueTurn (S x)ᵀ i j * c j = c i) (i : Fin 4) (x : M) :
    (MetricBundle.trivial (T.regauge S hS hm) ℝ).values.deriv i (fun _ => c) x = 0 := by
  set F := MetricBundle.trivial (T.regauge S hS hm) ℝ
  let k : (T.regauge S hS hm).Index := (T.regauge S hS hm).index x
  have hk : x ∈ T.source k := T.mem_source_index x
  have h1 : F.values.read k (fun _ => c) =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
    refine PiLp.ext fun i => (F.values_turn_apply k y c i).trans ?_
    have h2 : (T.regauge S hS hm).turn k y = (S y)ᵀ := by
      show T.turn k y * (S y)ᵀ = _
      rw [hT.turn hy, one_mul]
    rw [h2]
    exact hc y i
  have h2 : F.values.form k i x c = 0 := PiLp.ext fun j => by
    rw [F.values_form_apply, hT.connection_regauge hS hm hk]
    simp [F, valueForm, MetricBundle.trivial]
  have h3 : frameDeriv (T.regauge S hS hm).frame i (F.values.read k fun _ => c) x = 0 :=
    congrArg (fun L : E →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ => L ((T.regauge S hS hm).frame i x))
      (h1.mfderiv_eq.trans mfderiv_const)
  refine (congrArg (F.values.turn k x).symm ?_).trans (map_zero _)
  rw [h3, h1.self_of_nhds, h2, add_zero]

end FurtherProofs.InstantonKnot.MetricFrame
