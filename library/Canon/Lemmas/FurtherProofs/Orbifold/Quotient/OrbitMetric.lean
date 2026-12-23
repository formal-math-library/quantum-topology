/-
Metrics on the orbit spaces of involutions.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedPositive
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitSpace

/-!
# Metrics on orbit spaces

The orbit space of an involution which keeps an orientation has metrics with positive frames.

## Main result

* `FurtherProofs.Orbifold.SmoothInvolution.exists_isOriented`
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.Orbifold.SmoothInvolution

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N]
  [BorelSpace N] {ι : SmoothInvolution I N} {o : Manifold.Orientation I N} {n : ℕ}

/-- **Metrics on the orbit space.** -/
theorem exists_isOriented (ho : o.Preserves o ι.toFun) (hn : finrank ℝ E = n) (hn0 : 0 < n) :
    ∃ T : MetricFrame I ι.OrbitSpace n,
      (show InstantonKnot.MetricFrame I N n from T.cover).IsOriented o := by
  obtain ⟨S, hS⟩ := InstantonKnot.MetricFrame.exists_isOriented o hn hn0
  suffices h : ∃ T : MetricFrame I ι.OrbitSpace n,
      InstantonKnot.MetricFrame.IsPositive T.cover S (.refl N) by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, hS.of_isPositive hT.symm⟩
  refine exists_metricFrame (X := ι.OrbitSpace) (S := S) fun m {y} hy hr => ?_
  let φ : OpenPartialHomeomorph N N := move (X := ι.OrbitSpace) m
  have h1 : ContMDiffOn I I ∞ φ φ.source := contMDiffOn_move (X := ι.OrbitSpace) m
  have h2 : ContMDiffOn I I ∞ φ.symm φ.target := contMDiffOn_move_symm (X := ι.OrbitSpace) m
  have h3 := hS.isPositive hS h1 h2 fun z _ => by
    obtain h3 | h3 := Int.units_eq_one_or m
    · exact (o.preservesAt_id z).congr_of_eventuallyEq (.of_forall fun z => (if_pos h3).symm)
    · exact (ho z).congr_of_eventuallyEq (.of_forall fun z => (if_neg (h3 ▸ by decide)).symm)
  obtain ⟨B, hB, h4⟩ := h3.exists_matrix y hy
  have h5 : S.derivMatrix S φ y = B := S.eq_of_sum_smul_frame_eq (x := φ y) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum S S φ y i).symm.trans (h4 i)
  exact (congrArg (fun A => 0 < Matrix.det A) h5).mpr hB

end FurtherProofs.Orbifold.SmoothInvolution
