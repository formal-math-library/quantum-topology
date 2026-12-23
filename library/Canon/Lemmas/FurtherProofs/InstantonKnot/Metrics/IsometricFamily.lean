/-
Families of metrics for other frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix

/-!
# Families of metrics for other frames

A smooth family of metrics on a manifold is given by matrices in orthonormal frames of one metric.
Here these frames become those of a metric of the family.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isSmoothFamily_isIsometry`: the theorem.
-/

open scoped Manifold ContDiff Matrix MatrixOrder
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}

/-- **A smooth family of metrics in the frames of one of them.** -/
theorem exists_isSmoothFamily_isIsometry {G' : P → T'.Stretch} (hG' : IsSmoothFamily G') {p₀ : P}
    (h : (T'.stretch (G' p₀)).IsIsometry T (.refl M)) : ∃ G : P → T.Stretch, IsSmoothFamily G ∧
      (∀ p x, ((G p).toFun x).PosDef) ∧
      (∀ p, (T'.stretch (G' p)).IsIsometry (T.stretch (G p)) (.refl M)) ∧
      ∀ p x, (G' p).toFun x = (G' p₀).toFun x → (G p).toFun x = 1 := by
  have h1 (x : M) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      T.derivMatrix T' id x = R * (G' p₀).toFun x := by
    obtain ⟨R, hR, h1⟩ := h.symm.exists_turn x trivial
    refine ⟨R, hR, T'.eq_of_sum_smul_frame_eq (x := x) fun i => ?_⟩
    rw [sum_mul_smul]
    exact (mfderiv_frame_eq_sum T T' id x i).symm.trans (h1 i)
  have h0 (x : M) : 0 < (T.derivMatrix T' id x).det := by
    obtain ⟨R, hR, h2⟩ := h1 x
    rw [h2, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, one_mul]
    exact (G' p₀).det_pos x
  refine ⟨_, hG'.comap (T' := T) contMDiff_snd (fun _ => contMDiff_id) fun _ => h0,
    fun p => (G' p).posDef_comap contMDiff_id h0, fun p => ?_, fun p x hx => ?_⟩
  · exact (⟨contMDiffOn_id, contMDiffOn_id, fun x _ => ⟨_, (G' p).comapTurn_mem contMDiff_id h0 x,
      mfderiv_stretch_eq_iff.2 ((G' p).comap_mul_derivMatrix contMDiff_id h0 x)⟩⟩ :
        (T.stretch ((G' p).comap contMDiff_id h0)).IsIsometry (T'.stretch (G' p)) (.refl M)).symm
  · obtain ⟨R, hR, h2⟩ := h1 x
    have h3 : (G' p).comapMatrix T id x = Rᵀ := by
      rw [Stretch.comapMatrix, h2, id, hx, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((G' p₀).det_pos x).ne'.isUnit, one_mul]
      exact Matrix.inv_eq_left_inv (transpose_mul_of_mem hR)
    show CFC.sqrt (((G' p).comapMatrix T id x)ᵀ * (G' p).comapMatrix T id x) = 1
    rw [h3, Matrix.transpose_transpose, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1]
    exact CFC.sqrt_one

end FurtherProofs.InstantonKnot.MetricFrame
