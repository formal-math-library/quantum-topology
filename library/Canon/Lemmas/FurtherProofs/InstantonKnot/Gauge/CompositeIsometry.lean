/-
Composites and inverses of isometries between Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# Composites of isometries

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.isIsometry`
* `FurtherProofs.InstantonKnot.MetricFrame.isIsometry_regauge`
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.trans`
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.symm`
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory
open Set Manifold

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {K : Type*} [TopologicalSpace K] [ChartedSpace H'' K]
  [IsManifold I'' ∞ K] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {T'' : MetricFrame I'' K n} {j : OpenPartialHomeomorph N M} {i : OpenPartialHomeomorph K N}

theorem IsIdentification.isIsometry (h : T'.IsIdentification T j) : T'.IsIsometry T j :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => ⟨1, one_mem _, fun l =>
    (h.mfderiv_frame l x hx).trans (by simp [Matrix.one_apply])⟩⟩

/-- Other frames at the points do not change the metric. -/
theorem isIsometry_regauge {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i k, Measurable[borel M] fun x => S x i k) :
    (T.regauge S hS hm).IsIsometry T (.refl M) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨S x, hS x, fun i => by
    show mfderiv I I id x (∑ l, S x i l • T.frame l x) = _
    rw [mfderiv_id]
    rfl⟩⟩

namespace IsIsometry

theorem trans (h : T''.IsIsometry T' i) (h' : T'.IsIsometry T j) :
    T''.IsIsometry T (i.trans j) where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  exists_turn x hx := by
    obtain ⟨A, hA, hA'⟩ := h.exists_turn x hx.1
    obtain ⟨B, hB, hB'⟩ := h'.exists_turn (i x) hx.2
    refine ⟨A * B, mul_mem hA hB, fun l => ?_⟩
    have h1 := mfderiv_comp x
      ((h'.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((h.contMDiffOn.contMDiffAt (i.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
    refine (congrArg (fun L : TangentSpace I'' x →L[ℝ] TangentSpace I (j (i x)) =>
      L (T''.frame l x)) h1).trans ?_
    refine (congrArg (mfderiv I' I j (i x)) (hA' l)).trans ?_
    rw [map_sum, sum_mul_smul]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (hB' m))

theorem symm (h : T'.IsIsometry T j) : T.IsIsometry T' j.symm := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  refine ⟨h.contMDiffOn_symm, by simpa using h.contMDiffOn, fun y hy => ⟨(S y)ᵀ, ?_, fun l => ?_⟩⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
      Matrix.det_transpose]
    exact ⟨by simpa using transpose_mul_of_mem (hS y),
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hS y)).2⟩
  · have h2 := h1.symm.mfderiv_frame
    have h3 : T.frame l y = ∑ m, (S y)ᵀ l m • (T.regauge S hS hm).frame m y := by
      have h4 : (T.regauge S hS hm).frame = fun i y => ∑ l, S y i l • T.frame l y := rfl
      rw [h4, ← sum_mul_smul, transpose_mul_of_mem (hS y)]
      simp [Matrix.one_apply]
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h2 m y hy))

theorem restrOpen (h : T'.IsIsometry T j) {s : Set N} (hs : IsOpen s) :
    T'.IsIsometry T (j.restrOpen s hs) :=
  ⟨h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left,
    fun x hx => h.exists_turn x hx.1⟩

/-- Only the metrics on the source and on the target matter. -/
theorem congr {G₁ G₂ : T.Stretch} {G₁' G₂' : T'.Stretch}
    (h : (T'.stretch G₁').IsIsometry (T.stretch G₁) j)
    (h' : ∀ x ∈ j.source, G₂'.toFun x = G₁'.toFun x ∧ G₂.toFun (j x) = G₁.toFun (j x)) :
    (T'.stretch G₂').IsIsometry (T.stretch G₂) j :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => by
    obtain ⟨R, hR, h1⟩ := h.exists_turn x hx
    refine ⟨R, hR, fun i => ?_⟩
    have h2 := h1 i
    simp only [stretch] at h2 ⊢
    rwa [(h' x hx).1, (h' x hx).2]⟩

end IsIsometry

end FurtherProofs.InstantonKnot.MetricFrame
