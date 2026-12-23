/-
The determinants of partial diffeomorphisms in frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Determinants in frames

The derivative of a partial diffeomorphism is given by matrices in the frames of the two manifolds.
The frames need not be continuous, but they are so up to rotations.  So the determinant is
continuous.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.continuousAt_det_derivMatrix`
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- The determinant of the derivative of a partial diffeomorphism in the frames is continuous. -/
theorem continuousAt_det_derivMatrix (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {x : N} (hx : x ∈ j.source) :
    ContinuousAt (fun y => (T'.derivMatrix T j y).det) x := by
  set k := T.index (j x)
  set m := T'.index x
  have hk := T.mem_source_index (j x)
  have hm := T'.mem_source_index x
  have h1 : ContinuousAt (fun y => (T'.pushMatrix T j k m y).det) (j x) := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ => (tendsto_finsetProd _ fun i _ => ?_).const_smul _
    refine ((contMDiffOn_pushMatrix hj hj' k m _ _).continuousOn |>.continuousAt ?_).tendsto
    refine ((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
      (T.isOpen_source k)).mem_nhds ⟨⟨j.map_source hx, ?_⟩, hk⟩
    rwa [mem_preimage, j.left_inv hx]
  refine (h1.comp (j.continuousAt hx)).congr ?_
  filter_upwards [j.open_source.mem_nhds hx, (T'.isOpen_source m).mem_nhds hm,
    (j.continuousAt hx).eventually ((T.isOpen_source k).mem_nhds hk)] with y hy hym hyk
  rw [Function.comp_apply, pushMatrix_eq m hyk fun i => (push_apply (T'.frame i) hy).trans
    (mfderiv_frame_eq_sum T' T j y i), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem m _)).2,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]

end FurtherProofs.InstantonKnot.MetricFrame
