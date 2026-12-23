import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Instances.Matrix

/-!
# The dual of a frame of vectors

Linearly independent vectors `v i` of an inner product space have a dual frame `w i`, the vectors of
their span with `⟪w i, v j⟫ = δ i j`. It depends continuously on the vectors.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Published2

variable {n V : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The dual frame of linearly independent vectors. -/
def dualFrame (v : n → V) (i : n) : V :=
  ∑ j, (Matrix.gram ℝ v)⁻¹ i j • v j

/-- The dual frame lies in the span of the vectors. -/
theorem dualFrame_mem_span (v : n → V) (i : n) :
    dualFrame v i ∈ Submodule.span ℝ (Set.range v) :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The inner products of the vectors with those of the dual frame. -/
theorem inner_dualFrame {v : n → V} (hv : LinearIndependent ℝ v) (i k : n) :
    ⟪dualFrame v i, v k⟫ = if i = k then 1 else 0 := by
  have h := congrFun₂ (Matrix.nonsing_inv_mul (Matrix.gram ℝ v)
    (isUnit_iff_ne_zero.2 (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hv))) i k
  simpa [dualFrame, sum_inner, inner_smul_left, Matrix.mul_apply, Matrix.one_apply] using h

/-- A vector of the span is the combination of the frame with its inner products with the dual
frame as coefficients. -/
theorem sum_inner_dualFrame_smul {v : n → V} (hv : LinearIndependent ℝ v) {x : V}
    (hx : x ∈ Submodule.span ℝ (Set.range v)) : ∑ i, ⟪dualFrame v i, x⟫ • v i = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_sum, inner_smul_right, inner_dualFrame hv]

/-- The orthogonal projection to the span of a frame. -/
theorem starProjection_span [FiniteDimensional ℝ V] {v : n → V} (hv : LinearIndependent ℝ v)
    (x : V) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i, ⟪dualFrame v i, x⟫ • v i := by
  set K := Submodule.span ℝ (Set.range v)
  rw [← sum_inner_dualFrame_smul hv (K.starProjection_apply_mem x)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • v i) ?_
  rw [← K.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.2 (dualFrame_mem_span v i)]

/-- The dual frame is linearly independent. -/
theorem linearIndependent_dualFrame {v : n → V} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (dualFrame v) := by
  refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
  simpa [sum_inner, inner_smul_left, inner_dualFrame hv] using congrArg (⟪·, v k⟫) hc

/-- The frame is determined by its products with a frame that spans the same space. -/
theorem eq_dualFrame {v w : n → V} (hw : LinearIndependent ℝ w)
    (hv : ∀ i, v i ∈ Submodule.span ℝ (Set.range w))
    (h : ∀ i k, ⟪v i, w k⟫ = if i = k then 1 else 0) : v = dualFrame w := by
  funext i
  have hle : Submodule.span ℝ (Set.range w) ≤ (innerₛₗ ℝ (v i - dualFrame w i)).ker :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun k => by
      simp [h, inner_dualFrame hw])
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hle (sub_mem (hv i) (dualFrame_mem_span w i))))

/-- The dual frame of the dual frame is the given one. -/
theorem dualFrame_dualFrame {v : n → V} (hv : LinearIndependent ℝ v) :
    dualFrame (dualFrame v) = v := by
  refine (eq_dualFrame (linearIndependent_dualFrame hv) (fun i => ?_) fun i k => ?_).symm
  · have h : ∑ j, Matrix.gram ℝ v i j • dualFrame v j = v i := by
      simp only [dualFrame, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply]
      rw [Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.2 (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hv))]
      simp [Matrix.one_apply]
    rw [← h]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [real_inner_comm, inner_dualFrame hv]
    simp [eq_comm]

/-- The dual frame depends continuously on the vectors. -/
theorem continuousOn_dualFrame :
    ContinuousOn (dualFrame : (n → V) → n → V) {v | LinearIndependent ℝ v} := by
  have hg : Continuous fun v : n → V => Matrix.gram ℝ v :=
    continuous_matrix fun i j => (continuous_apply i).inner (continuous_apply j)
  refine continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ => ?_
  refine ContinuousOn.smul ?_ (continuous_apply j).continuousOn
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hg.matrix_det.continuousOn.inv₀ fun v hv =>
    Matrix.det_gram_ne_zero_iff_linearIndependent.2 hv).mul
      ((hg.matrix_adjugate.matrix_elem i j).continuousOn)

end Published2
