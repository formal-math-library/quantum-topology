/-
Coordinates of a manifold which are adapted to a gauge at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume

/-!
# Coordinates at a point

Each point in the domain of a gauge has coordinates whose differentials there are the components of
tangent vectors in the gauge.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_pointCoordinates`.
-/

open scoped ContDiff Topology
open Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {x : M}

/-- Coordinates whose differentials at a point are the components in a gauge. -/
theorem MetricFrame.exists_pointCoordinates (T : MetricFrame I M n) {k : T.Index}
    (hx : x ∈ T.source k) : ∃ φ : M → EuclideanSpace ℝ (Fin n), φ x = 0 ∧
      (∀ᶠ u in 𝓝 x, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ u) ∧
      ∀ i, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ x (T.gauge k i x) =
        EuclideanSpace.single i (1 : ℝ) := by
  let b : Module.Basis (Fin n) ℝ E := (T.isLocalFrameOn_gauge k).toBasisAt hx
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (b.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv
  have hL (i : Fin n) : L (T.gauge k i x) = EuclideanSpace.single i (1 : ℝ) := by
    refine (congrArg L ((T.isLocalFrameOn_gauge k).toBasisAt_coe hx i)).symm.trans ?_
    refine (b.equiv_apply i _ _).trans ?_
    simp
  have hs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun u => L (extChartAt I x u) - L (extChartAt I x x)) (chartAt H x).source :=
    (L.contDiff.sub contDiff_const).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  refine ⟨fun u => L (extChartAt I x u) - L (extChartAt I x x), by simp, ?_, fun i => ?_⟩
  · filter_upwards [chart_source_mem_nhds H x] with u hu
    exact hs.contMDiffAt ((chartAt H x).open_source.mem_nhds hu)
  · have h1 := hasMFDerivAt_extChartAt (I := I) (mem_chart_source H x)
    have h2 := (L.hasFDerivAt.sub_const (L (extChartAt I x x)) (x := extChartAt I x x)).hasMFDerivAt
    have h3 := (h2.comp x h1).mfderiv
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source H x)] at h3
    refine (DFunLike.congr_fun h3 _).trans ?_
    refine Eq.trans ?_ (hL i)
    exact congrArg L (tangentCoordChange_self (mem_extChartAt_source x))

end FurtherProofs.InstantonKnot
