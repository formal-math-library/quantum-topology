/-
Isometries on a dense set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry

/-!
# Maps which are isometries on a dense set

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.isIsometry_of_dense`: a partial diffeomorphism is an
  isometry if its derivatives at a dense set of points are rotations.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

theorem isClosed_specialOrthogonalGroup :
    IsClosed (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
    ext A
    exact Matrix.mem_specialOrthogonalGroup_iff.trans
      (and_congr_left fun _ => Matrix.mem_orthogonalGroup_iff (Fin n) ℝ)
  rw [h1]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
    continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- **A map is an isometry if it is so at the points of a dense set.** -/
theorem isIsometry_of_dense {D : Set N} (hD : Dense D) (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h : ∀ x ∈ j.source ∩ D, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i,
      mfderiv I' I j x (T'.frame i x) = ∑ l, R i l • T.frame l (j x)) : T'.IsIsometry T j where
  contMDiffOn := hj
  contMDiffOn_symm := hj'
  exists_turn x hx := by
    set m := T'.index x
    set k := T.index (j x)
    have hm := T'.mem_source_index x
    have hk := T.mem_source_index (j x)
    have hW := (j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter (T.isOpen_source k)
    have hxW : j x ∈ j.target ∩ j.symm ⁻¹' T'.source m ∩ T.source k :=
      ⟨⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩, hk⟩
    have h1 : Tendsto (fun z => T'.pushMatrix T j k m (j z)) (𝓝 x)
        (𝓝 (T'.pushMatrix T j k m (j x))) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun p =>
        ((contMDiffOn_pushMatrix hj hj' k m i p).contMDiffAt (hW.mem_nhds hxW)).continuousAt.tendsto
          |>.comp (j.continuousAt hx)
    have h2 : T'.pushMatrix T j k m (j x) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
      refine isClosed_specialOrthogonalGroup.mem_of_frequently_of_tendsto ?_ h1
      refine ((mem_closure_iff_frequently.1 (hD x)).and_eventually (inter_mem
        (j.open_source.mem_nhds hx) (j.continuousAt hx (hW.mem_nhds hxW)))).mono fun z hz => ?_
      obtain ⟨R, hR, h3⟩ := h z ⟨hz.2.1, hz.1⟩
      rw [pushMatrix_eq m hz.2.2.2 fun i => (push_apply _ hz.2.1).trans (h3 i)]
      exact mul_mem (mul_mem (T'.turn_mem _ _) hR) (transpose_mem (T.turn_mem _ _))
    refine ⟨(T'.turn m x)ᵀ * T'.pushMatrix T j k m (j x) * T.turn k (j x),
      mul_mem (mul_mem (transpose_mem (T'.turn_mem _ _)) h2) (T.turn_mem _ _), fun i => ?_⟩
    have h3 (q : Fin n) : ∑ p, T'.pushMatrix T j k m (j x) q p • ∑ l, T.turn k (j x) p l •
        T.frame l (j x) = ∑ r, T'.turn m x q r • mfderiv I' I j x (T'.frame r x) := by
      refine ((T.isLocalFrameOn k).coeff_sum_eq (push I I' j _) hk).symm.trans ?_
      refine (push_apply _ hx).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_))
      exact map_smul _ _ _
    rw [sum_mul_smul, sum_mul_smul]
    simp only [h3]
    rw [← sum_mul_smul, transpose_mul_of_mem (T'.turn_mem m x)]
    simp [Matrix.one_apply]

end FurtherProofs.InstantonKnot.MetricFrame
