/-
The metric of a frame, in the charts of an atlas.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Oriented

/-!
# The metric of a frame

On a manifold with a smooth frame the charts of each atlas carry the metric for which the frame is
orthonormal.  If frame and atlas are positive, then the frame differs from the frames of this metric
by rotations.

## Main definition

* `FurtherProofs.InstantonKnot.Official.frameMetric`: the metric.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_turn_frameMetric`: the rotations.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Module InstantonWeb InstantonFloer GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}
  {e : Fin n → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

variable (A) in
/-- The components of the coordinate fields of a chart in the frame. -/
def frameMatrix (i : A.Index) (p : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun b μ => he.coeff b p (coordField A i μ p)

/-- The components of the frame in the coordinates are the inverse matrix. -/
theorem coordinates_mul_frameMatrix (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {p : M}
    (hp : p ∈ A.chart i '' A.domain i) :
    (Matrix.of fun μ b => coordinates A i p (e b p) μ) * frameMatrix A he i p = 1 := by
  ext μ ν
  have h := he.coeff_sum_eq (coordField A i ν) (mem_univ p)
  have h1 := congrArg (fun v => coordinates A i p v μ) h
  rw [coordinates_coordField hA hp, map_sum] at h1
  simp only [map_smul] at h1
  have h2 : (∑ b, he.coeff b p (coordField A i ν p) • coordinates A i p (e b p)) μ =
      ∑ b, he.coeff b p (coordField A i ν p) * coordinates A i p (e b p) μ := by simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => mul_comm _ _) (h2.symm.trans (h1.symm.trans ?_))
  simp

/-- **The metric of a frame.** -/
def frameMetric (hA : ∀ i, Convex ℝ (A.domain i)) : BifoldMetric A where
  gram i x := (frameMatrix A he i (A.chart i x))ᵀ * frameMatrix A he i (A.chart i x)
  contDiffOn_gram i μ ν := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have h (b μ : Fin n) :
        ContDiffOn ℝ ∞ (fun x => frameMatrix A he i (A.chart i x) b μ) (A.domain i) := fun x hx =>
      ((contMDiffAt_coeff he isOpen_univ (mem_univ _) (contMDiffAt_coordField hA ⟨x, hx, rfl⟩ μ)
        b).comp x (A.contMDiffAt_chart i x hx
          (isFree_of_mem_domain hx))).contDiffAt.contDiffWithinAt
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun b _ => (h b μ).mul (h b ν)
  posDef_gram i x hx := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit
      (IsUnit.of_mul_eq_one_right _ (coordinates_mul_frameMatrix he hA ⟨x, hx, rfl⟩)))
  gram_lift i j U ψ hl r hr := by
    have h : frameMatrix A he i (A.chart i r) =
        frameMatrix A he j (A.chart j (ψ r)) * jacobian ψ r := by
      ext b μ
      rw [hl.2.2.2.2 r hr, Matrix.mul_apply, frameMatrix, Matrix.of_apply,
        coordField_eq_sum hA hl hr, map_sum]
      exact Finset.sum_congr rfl fun ν _ => (map_smul _ _ _).trans (mul_comm _ _)
    rw [h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- **The rotations** between a positive frame and the frames of its metric. -/
theorem exists_turn_frameMetric {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
    {o : Manifold.Orientation (𝓡 3) M} (f : Closed.OrientedFrame o)
    (h : Admissible.IsPositiveAtlas o A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (p : M) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ a, f.toFun a p =
      ∑ b, R a b • (frameCover (frameMetric f.isFrame hA) ho hA).toMetricFrame.frame b p := by
  set T := (frameCover (frameMetric f.isFrame hA) ho hA).toMetricFrame
  obtain ⟨hn, hT⟩ := isOriented_frameCover h (frameMetric f.isFrame hA) ho hA
  obtain ⟨B, hB, hfB⟩ : ∃ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det ∧
      ∀ a, f.toFun a p = ∑ b, B a b • T.frame b p := by
    have h1 : frameSign (o.toFun p) (fun i => f.toFun (Fin.cast hn i) p) = 1 := by
      refine (congrArg _ (funext fun i => ?_)).trans (frameSign_basis_of_eq (f.positive p))
      rw [Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl
    obtain ⟨B, hB, hfB⟩ := exists_matrix_of_frameSign h1 (hT p)
    let s := finCongr hn.symm
    refine ⟨B.submatrix s s, by rwa [Matrix.det_submatrix_equiv_self], fun a => ?_⟩
    exact (hfB (s a)).trans (s.sum_comp fun l => B (s a) l • T.frame (Fin.cast hn l) p).symm
  set i := ((frameCover (I := 𝓡 3) (frameMetric f.isFrame hA) ho hA).first p).1
  have hp : p ∈ A.chart i '' A.domain i :=
    (frameCover (I := 𝓡 3) (frameMetric f.isFrame hA) ho hA).mem_source_first p
  set Q := root (frameMetric f.isFrame hA) i (inv A i p) with hQ
  set C := frameMatrix A f.isFrame i p
  have hQ1 : Q.PosDef ∧ Q * Q = ((frameMetric f.isFrame hA).gram i (inv A i p))⁻¹ :=
    (exists_root (frameMetric f.isFrame hA) i).choose_spec.2 _ (inv_spec hp).1
  have hG : (frameMetric f.isFrame hA).gram i (inv A i p) = Cᵀ * C := by
    show (frameMatrix A f.isFrame i (A.chart i (inv A i p)))ᵀ * _ = _
    rw [(inv_spec hp).2]
  have hD : C * (Q * Bᵀ) = 1 := by
    rw [mul_eq_one_comm, ← coordinates_mul_frameMatrix f.isFrame hA hp]
    congr 1
    ext μ a
    have h1 := congrArg (fun v => coordinates A i p v μ) (hfB a)
    rw [map_sum] at h1
    simp only [map_smul] at h1
    refine Eq.trans ?_ h1.symm
    have h2 (b : Fin 3) : coordinates A i p (T.frame b p) = column _ i b (inv A i p) :=
      coordinates_chartFrame _ (hA i) hp b
    simp [h2, column, Matrix.mul_apply, mul_comm, hQ]
  have h1 : Q * (Cᵀ * C) * Q = 1 := by
    rw [mul_eq_one_comm, ← mul_assoc, hQ1.2, ← hG, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1
        ((frameMetric f.isFrame hA).posDef_gram i _ (inv_spec hp).1).isUnit)]
  have h2 : B * Bᵀ = 1 := by
    have h3 := congrArg (fun X => Xᵀ * X) hD
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one, mul_one,
      show Qᵀ = Q by simpa using hQ1.1.isHermitian.eq] at h3
    calc B * Bᵀ = B * (Q * (Cᵀ * C) * Q) * Bᵀ := by rw [h1, mul_one]
      _ = 1 := by rw [← h3]; simp only [mul_assoc]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  exact ⟨B, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h2, by nlinarith⟩, hfB⟩

end FurtherProofs.InstantonKnot.Official
