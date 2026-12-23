/-
Partial diffeomorphisms which keep the orientation at one place of each component.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# The orientation on components

A partial diffeomorphism keeps the orientation if it does so at one place of each component of its
domain, since the sign of its determinant is locally constant.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isPositive_of_connectedComponentIn`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- The determinant of a partial diffeomorphism in two gauges is that in the frames. -/
theorem det_pushMatrix {k : T.Index} {m : T'.Index} {x : N} (hx : x ∈ j.source)
    (hk : j x ∈ T.source k) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)) :
    (T'.pushMatrix T j k m (j x)).det = B.det := by
  rw [pushMatrix_eq m hk fun i => (push_apply (T'.frame i) hx).trans (hB i), Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1
      (T'.turn_mem m _)).2, (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul,
    mul_one]

/-- A partial diffeomorphism has a determinant at each place. -/
theorem exists_det_ne_zero (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {x : N} (hx : x ∈ j.source) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x) := by
  set k := T.index (j x)
  set m := T'.index x
  have hk : j x ∈ T.source k := T.mem_source_index _
  set A := T'.pushMatrix T j k m (j x)
  have hA (i : Fin n) : mfderiv I' I j x (∑ q, T'.turn m x i q • T'.frame q x) =
      ∑ p, A i p • ∑ q, T.turn k (j x) p q • T.frame q (j x) :=
    (push_apply (fun x => ∑ q, T'.turn m x i q • T'.frame q x) hx).symm.trans
      ((T.isLocalFrameOn k).coeff_sum_eq (push I I' j _) hk)
  have h1 : Function.LeftInverse (mfderiv I I' j.symm (j x)) (mfderiv I' I j x) := fun v => by
    have h2 : j.symm ∘ j =ᶠ[𝓝 x] id := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy using j.left_inv hy
    have h3 := mfderiv_comp x ((hj'.contMDiffAt (j.open_target.mem_nhds
      (j.map_source hx))).mdifferentiableAt (by simp))
        ((hj.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [h2.mfderiv_eq, mfderiv_id] at h3
    exact (congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L v) h3).symm
  refine ⟨(T'.turn m x)ᵀ * A * T.turn k (j x), ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem m _)).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]
    intro h2
    obtain ⟨w, hw, hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h2
    refine hw (funext fun i => Fintype.linearIndependent_iff.1
      ((T'.isLocalFrameOn m).linearIndependent (T'.mem_source_index x)) w (h1.injective ?_) i)
    rw [map_sum, map_zero]
    refine (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
      (congrArg (w i • ·) (hA i))).trans ?_
    simp only [Finset.smul_sum (r := w _), smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_smul, show ∑ i, w i * A i p = 0 from congrFun hwA p, zero_smul]
  · have h2 : T'.frame i x = ∑ a, (T'.turn m x)ᵀ i a • ∑ q, T'.turn m x a q • T'.frame q x := by
      rw [← sum_mul_smul, transpose_mul_of_mem (T'.turn_mem m x)]
      simp [Matrix.one_apply]
    rw [Matrix.mul_assoc, sum_mul_smul, h2, map_sum]
    refine Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
    exact (hA a).trans (sum_mul_smul A _ _ a).symm

/-- **The orientation on one place of each component is enough.** -/
theorem isPositive_of_connectedComponentIn (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h : ∀ x ∈ j.source, ∃ y ∈ connectedComponentIn j.source x, ∃ i : OpenPartialHomeomorph N M,
      y ∈ i.source ∧ i =ᶠ[𝓝 y] j ∧ T'.IsPositive T i) : T'.IsPositive T j := by
  choose! B hB0 hB using fun x (hx : x ∈ j.source) =>
    exists_det_ne_zero (T := T) (T' := T') hj hj' hx
  have hc : ContinuousOn (fun x => (B x).det) j.source := fun x₀ hx₀ => by
    set k := T.index (j x₀)
    set m := T'.index x₀
    have h1 : ContinuousAt (fun y => (T'.pushMatrix T j k m y).det) (j x₀) := by
      refine (continuous_id.matrix_det.continuousAt).comp (continuousAt_pi.2 fun i =>
        continuousAt_pi.2 fun p => (contMDiffOn_pushMatrix hj hj' k m i p).continuousOn.continuousAt
          (((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
            (T.isOpen_source k)).mem_nhds ⟨⟨j.map_source hx₀, ?_⟩, T.mem_source_index _⟩))
      rw [mem_preimage, j.left_inv hx₀]
      exact T'.mem_source_index x₀
    refine ((h1.comp (j.continuousAt hx₀)).congr ?_).continuousWithinAt
    filter_upwards [j.open_source.mem_nhds hx₀, (j.continuousAt hx₀).preimage_mem_nhds
      ((T.isOpen_source k).mem_nhds (T.mem_source_index _))] with y hy hyk
    exact det_pushMatrix hy hyk (hB y hy)
  refine ⟨hj, hj', fun x hx => ⟨B x, ?_, hB x hx⟩⟩
  obtain ⟨y, hy, i, hyi, hij, hi⟩ := h x hx
  have hyj := connectedComponentIn_subset _ _ hy
  have h1 : 0 < (B y).det := by
    obtain ⟨A, hA, hA'⟩ := hi.exists_matrix y hyi
    rw [← det_pushMatrix (m := T'.index y) hyj (T.mem_source_index _) (hB y hyj),
      det_pushMatrix hyj (T.mem_source_index _) (B := A) fun l => ?_]
    · exact hA
    · rw [← hij.mfderiv_eq]
      exact (hA' l).trans (congrArg (fun z => (∑ q, A l q • T.frame q z : E)) hij.eq_of_nhds)
  have h2 := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hc.isOpen_inter_preimage j.open_source isOpen_Ioi)
    (hc.isOpen_inter_preimage j.open_source isOpen_Iio)
    (disjoint_left.2 fun z hz hz' => lt_asymm (show 0 < (B z).det from hz.2) hz'.2)
    (fun z hz => ?_) ⟨y, hy, hyj, h1⟩
  · exact (h2 (mem_connectedComponentIn hx)).2
  · have hzj := connectedComponentIn_subset _ _ hz
    exact (hB0 z hzj).lt_or_gt.symm.imp (⟨hzj, ·⟩) (⟨hzj, ·⟩)

end FurtherProofs.InstantonKnot.MetricFrame
