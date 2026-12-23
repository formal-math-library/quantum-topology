/-
Metrics on the orbifold of a web.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.WebHomology.CoverOrientation

/-!
# Metrics on the orbifold of a web

The orbifold of a web in an oriented 3-manifold has metrics with positive orthonormal frames.

## Main result

* `FurtherProofs.WebHomology.IsBifold.exists_isOver`: the metric.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [OrbifoldSpace I X] {n : ℕ}
  {S : InstantonKnot.MetricFrame I (Cover I X) n} {o : Manifold.Orientation I X}
  {o' : Manifold.Orientation I (Cover I X)}

/-- The moves of an orbifold over an oriented manifold keep the orientation. -/
private theorem det_derivMatrix_move_pos (hS : S.IsOriented o')
    (hp : ∀ y ∈ regular, MDifferentiableAt I I (proj : Cover I X → X) y)
    (ho' : ∀ y ∈ regular, o'.PreservesAt o proj y) (m : Move I X) {y : Cover I X}
    (hy : y ∈ (move m).source) (hyr : y ∈ regular) : 0 < (S.derivMatrix S (move m) y).det := by
  have hm {z : Cover I X} (hz : z ∈ (move m).source) : ContMDiffAt I I ∞ (move m) z :=
    (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hz)
  have h1 := hS.isPositive hS (j := (move m).restrOpen regular isOpen_regular)
    ((contMDiffOn_move m).mono fun z hz => hz.1)
    ((contMDiffOn_move_symm m).mono fun z hz => hz.1) fun z hz => by
      have hmz := (move_mem_regular_iff m hz.1).2 hz.2
      refine (ho' _ hmz).of_comp_left ((ho' z hz.2).congr_of_eventuallyEq ?_) (hp _ hmz)
        ((hm hz.1).mdifferentiableAt (by simp))
      filter_upwards [(move m).open_source.mem_nhds hz.1] with w hw
      exact (proj_move m hw).symm
  obtain ⟨B, hB, h2⟩ := h1.exists_matrix y ⟨hy, hyr⟩
  rwa [S.eq_of_sum_smul_frame_eq (x := move m y) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum S S (move m) y i).symm.trans (h2 i)]

/-- Frames which are positive in the manifold over the orbifold. -/
private theorem isOver_of_isPositive {T : MetricFrame I X n} (hS : S.IsOriented o')
    (ho' : ∀ y ∈ regular, o'.PreservesAt o proj y)
    (hT : T.cover.IsPositive S (.refl (Cover I X))) : T.IsOver o := by
  obtain ⟨rfl, h1⟩ := hS
  refine ⟨rfl, fun y hy => (frameSign_mfderiv_of_preservesAt (ho' y hy) rfl
    fun i => T.cover.frame i y).trans ?_⟩
  obtain ⟨B, hB, h2⟩ := hT.exists_matrix y (mem_univ y)
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (InstantonKnot.frameSign_sum_smul (h1 y) hB)
  exact (congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i y)) mfderiv_id).symm.trans (h2 i)

end

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N] {K V : Set N}

/-- **The orbifold of a web has metrics.** -/
theorem IsBifold.exists_isOver (h : IsBifold K V) (o : Manifold.Orientation (𝓡 3) N) :
    ∃ T : MetricFrame (𝓡 3) N 3, T.IsOver o := by
  obtain ⟨o', ho'⟩ := h.exists_preservesAt o
  obtain ⟨S, hS⟩ := InstantonKnot.MetricFrame.exists_isOriented o' finrank_euclideanSpace_fin
    three_pos
  obtain ⟨T, hT⟩ := exists_metricFrame fun m {y} => det_derivMatrix_move_pos hS
    (fun y hy => (h.isLocalDiffeomorphAt ((h.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp))
    ho' m
  exact ⟨T, isOver_of_isPositive hS ho' hT⟩

end FurtherProofs.WebHomology
