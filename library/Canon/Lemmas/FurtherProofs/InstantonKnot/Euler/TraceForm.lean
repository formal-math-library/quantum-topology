/-
Traces of the curvature of a metric bundle are exact near each point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ClosedForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature

/-!
# Traces of the curvature

The trace of the product of the curvature of a metric bundle with a parallel endomorphism is a
closed two-form: in a gauge it is the exterior derivative of the trace of the connection form.

## Main result

* `FurtherProofs.InstantonKnot.IsParallel.exists_extDeriv_eventuallyEq`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {L : V →ₗ[ℝ] V}

/-- **Traces of the curvature are exact near each point.** -/
theorem IsParallel.exists_extDeriv_eventuallyEq (hL : IsParallel F F L) (x : M) :
    ∃ a, (trivial T ℝ).forms.IsSmooth a ∧ ∀ᶠ y in 𝓝 x, ∀ i j, (trivial T ℝ).extDeriv a i j y =
      LinearMap.trace ℝ V ((F.curvatureMap i j y : V →ₗ[ℝ] V) ∘ₗ L) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x
  let τ : (V →L[ℝ] V) →L[ℝ] ℝ := (LinearMap.trace ℝ V ∘ₗ LinearMap.lcomp ℝ V L ∘ₗ
    ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
  have hτ (A : V →L[ℝ] V) : τ A = LinearMap.trace ℝ V ((A : V →ₗ[ℝ] V) ∘ₗ L) := rfl
  have hφ (i : Fin n) {y : M} (hy : y ∈ T.source k) := F.contMDiffAt_gaugeForm hy i
  refine exists_extDeriv_eventuallyEq_of_gauge (k := k) (x := ⟨x, T.mem_source_index x⟩)
    (a := fun i y => τ (F.gaugeForm k i y)) (fun i y => ?_)
    (η := fun y i j => LinearMap.trace ℝ V ((F.curvatureMap i j y : V →ₗ[ℝ] V) ∘ₗ L))
    (.of_forall fun y i j => ?_)
  · exact τ.contMDiff.contMDiffAt.comp y ((hφ i y.2).comp y (contMDiff_subtype_val y))
  · have h1 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i (fun y => τ (F.gaugeForm k j y)) y =
        τ (frameDeriv (T.gauge k) i (F.gaugeForm k j) y) := by
      have h2 := (hφ j y.2).mdifferentiableAt (by simp)
      rw [MetricFrame.frameDeriv_gaugeFrame_eq (f := fun y => τ (F.gaugeForm k j y))
        (τ.mdifferentiableAt.comp _ h2)]
      exact frameDeriv_clm_apply (T.gauge k) i τ h2
    have h2 : τ ⁅F.gaugeForm k i y, F.gaugeForm k j y⁆ = 0 := by
      have h3 : ⁅(F.gaugeForm k j y : V →ₗ[ℝ] V), L⁆ = 0 := by
        refine LinearMap.ext fun p => sub_eq_zero.2 ?_
        show F.gaugeForm k j y (L p) = L (F.gaugeForm k j y p)
        simp only [gaugeForm_apply, hL.form y.2, map_sum, map_smul]
      refine (LinearMap.trace_lie_mul_eq (F.gaugeForm k i y : V →ₗ[ℝ] V)
        (F.gaugeForm k j y : V →ₗ[ℝ] V) L).trans ?_
      rw [h3, mul_zero, map_zero]
    have h3 : (F.gaugeCurvature k i j y : V →ₗ[ℝ] V) ∘ₗ L = ∑ a, ∑ b,
        (T.turn k y i a * T.turn k y j b) • (F.turn k y).toLinearEquiv.conj
          ((F.curvatureMap a b y : V →ₗ[ℝ] V) ∘ₗ L) := by
      refine LinearMap.ext fun p => ?_
      obtain ⟨q, rfl⟩ := (F.turn k y).surjective p
      have h := F.sum_turn_curvatureMap y.2 i j (L q)
      rw [hL.turn y.2] at h
      simpa [LinearEquiv.conj_apply] using h.symm
    have h4 := congrArg (LinearMap.trace ℝ V) h3
    simp only [map_sum, map_smul, LinearMap.trace_conj'] at h4
    rw [h1, h1, ← h4, ← hτ, gaugeCurvature, map_sub, map_add, map_sub, map_sum, h2, add_zero]
    simp only [map_smul, smul_eq_mul, T.structureFunction_gaugeFrame]

end FurtherProofs.InstantonKnot
