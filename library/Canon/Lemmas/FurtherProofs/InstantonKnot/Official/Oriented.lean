/-
The frames of the metrics of instanton homology are positive.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The orientation of the official frames

The charts of the data of instanton homology are positive, so the orthonormal frames in them are
positive bases.

## Main result

* `FurtherProofs.InstantonKnot.Official.isOriented_frameCover`.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.Marking
  GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- **The frames of a positive atlas are positive.** -/
theorem isOriented_frameCover {o : Manifold.Orientation I M} (h : IsPositiveAtlas o A)
    (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) :
    (frameCover g ho hA : FrameCover I M 3).toMetricFrame.IsOriented o := by
  refine ⟨finrank_euclideanSpace_fin, fun x => ?_⟩
  set C : FrameCover I M 3 := frameCover g ho hA
  have hx : x ∈ A.chart (C.first x).1 '' A.domain (C.first x).1 := C.mem_source_first x
  generalize hi : (C.first x).1 = i at hx
  obtain ⟨L, hL, hL'⟩ := exists_equiv_coordinates (I := I) (hA i) hx
  have hr := inv_spec hx
  have h1 : ∀ y, A.chart i (inv A i x) = y → frameSign (o.toFun y) (fun k =>
      (L.symm (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 3))) = 1 := by
    rintro _ rfl
    simp only [hL']
    exact (h i).2 _ hr.1
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h2 : 0 < ((root g i (inv A i x)).transpose.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    exact ((exists_root g i).choose_spec.2 _ hr.1).1.det_pos
  refine Eq.trans (congrArg _ (funext fun k => ?_)) (frameSign_sum_smul (h1 x hr.2) h2)
  show chartFrame g (C.first x).1 _ x = _
  rw [hi, chartFrame_eq g L hL]
  have h3 : column g i (e k) (inv A i x) =
      ∑ l, root g i (inv A i x) (e l) (e k) • EuclideanSpace.single (e l) (1 : ℝ) := by
    rw [e.sum_comp fun μ => root g i (inv A i x) μ (e k) • EuclideanSpace.single μ (1 : ℝ)]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr _).symm.trans (by simp [column])
  refine (congrArg L.symm h3).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact map_smul _ _ _

end FurtherProofs.InstantonKnot.Official
