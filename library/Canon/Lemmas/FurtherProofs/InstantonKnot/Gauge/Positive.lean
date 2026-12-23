/-
Partial diffeomorphisms which keep the orientation of the frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry

/-!
# Orientations

A manifold with frames is oriented by them.  A partial diffeomorphism keeps the orientation if its
matrices in the frames have positive determinants.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsPositive`: the condition.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsPositive.trans`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsPositive.symm`: composites and inverses.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {K : Type*} [TopologicalSpace K] [ChartedSpace H'' K]
  [IsManifold I'' ∞ K] {n : ℕ}

/-- A partial diffeomorphism which keeps the orientation of the frames. -/
structure IsPositive (T' : MetricFrame I' N n) (T : MetricFrame I M n)
    (j : OpenPartialHomeomorph N M) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  exists_matrix (x : N) : x ∈ j.source → ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
    ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)

variable {T : MetricFrame I M n} {T' : MetricFrame I' N n} {T'' : MetricFrame I'' K n}
  {j : OpenPartialHomeomorph N M} {i : OpenPartialHomeomorph K N}

theorem IsIsometry.isPositive (h : T'.IsIsometry T j) : T'.IsPositive T j :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => by
    obtain ⟨R, hR, hR'⟩ := h.exists_turn x hx
    exact ⟨R, by rw [(Matrix.mem_specialOrthogonalGroup_iff.1 hR).2]; exact one_pos, hR'⟩⟩

theorem IsIdentification.isPositive (h : T'.IsIdentification T j) : T'.IsPositive T j :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => ⟨1, by simp, fun l =>
    (h.mfderiv_frame l x hx).trans (by simp [Matrix.one_apply])⟩⟩

namespace IsPositive

theorem contMDiffAt (h : T'.IsPositive T j) {x : N} (hx : x ∈ j.source) :
    ContMDiffAt I' I ∞ j x :=
  h.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)

theorem trans (h : T''.IsPositive T' i) (h' : T'.IsPositive T j) :
    T''.IsPositive T (i.trans j) where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  exists_matrix x hx := by
    obtain ⟨A, hA, hA'⟩ := h.exists_matrix x hx.1
    obtain ⟨B, hB, hB'⟩ := h'.exists_matrix (i x) hx.2
    refine ⟨A * B, by rw [Matrix.det_mul]; exact mul_pos hA hB, fun l => ?_⟩
    have h1 := mfderiv_comp x ((h'.contMDiffAt hx.2).mdifferentiableAt (by simp))
      ((h.contMDiffAt hx.1).mdifferentiableAt (by simp))
    refine (congrArg (fun L : TangentSpace I'' x →L[ℝ] TangentSpace I (j (i x)) =>
      L (T''.frame l x)) h1).trans ?_
    refine (congrArg (mfderiv I' I j (i x)) (hA' l)).trans ?_
    rw [map_sum, sum_mul_smul]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (hB' m))

theorem symm (h : T'.IsPositive T j) : T.IsPositive T' j.symm where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by simpa using h.contMDiffOn
  exists_matrix y hy := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    obtain ⟨B, hB, hB'⟩ := h.exists_matrix x hx
    refine ⟨B⁻¹, ?_, fun l => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_pos.2 hB
    have h1 : j.symm ∘ j =ᶠ[𝓝 x] id := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy
      exact j.left_inv hy
    have h2 := mfderiv_comp x ((h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds
      (j.map_source hx))).mdifferentiableAt (by simp)) ((h.contMDiffAt hx).mdifferentiableAt
        (by simp))
    rw [h1.mfderiv_eq, mfderiv_id] at h2
    have h3 (m : Fin n) : mfderiv I I' j.symm (j x) (mfderiv I' I j x (T'.frame m x)) =
        T'.frame m x :=
      (congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L (T'.frame m x)) h2).symm
    have h4 : T.frame l (j x) = ∑ m, B⁻¹ l m • mfderiv I' I j x (T'.frame m x) := by
      simp only [hB']
      rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ hB.ne'.isUnit]
      simp [Matrix.one_apply]
    rw [h4, map_sum, j.left_inv hx]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h3 m))

/-- Only the map near each point matters. -/
theorem of_forall (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h : ∀ x ∈ j.source, ∃ j' : OpenPartialHomeomorph N M,
      x ∈ j'.source ∧ j' =ᶠ[𝓝 x] j ∧ T'.IsPositive T j') : T'.IsPositive T j :=
  ⟨hj, hj', fun x hx => by
    obtain ⟨j', hx', h1, h2⟩ := h x hx
    obtain ⟨B, hB, hB'⟩ := h2.exists_matrix x hx'
    refine ⟨B, hB, fun l => ?_⟩
    have h3 := hB' l
    rw [h1.mfderiv_eq] at h3
    exact h3.trans (congrArg (fun y => (∑ m, B l m • (T.frame m y : E) : E)) h1.eq_of_nhds)⟩

theorem of_eqOnSource (h : T'.IsPositive T j) {j' : OpenPartialHomeomorph N M} (hj : j' ≈ j) :
    T'.IsPositive T j' :=
  .of_forall ((h.contMDiffOn.mono hj.source_eq.le).congr hj.eqOn)
    ((h.contMDiffOn_symm.mono hj.target_eq.le).congr hj.symm_eqOn_target) fun x hx =>
      ⟨j, hj.source_eq ▸ hx, by
        filter_upwards [j'.open_source.mem_nhds hx] with y hy using (hj.eqOn hy).symm, h⟩

theorem restrOpen (h : T'.IsPositive T j) {s : Set N} (hs : IsOpen s) :
    T'.IsPositive T (j.restrOpen s hs) :=
  ⟨h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left,
    fun x hx => h.exists_matrix x hx.1⟩

end IsPositive

end FurtherProofs.InstantonKnot.MetricFrame
