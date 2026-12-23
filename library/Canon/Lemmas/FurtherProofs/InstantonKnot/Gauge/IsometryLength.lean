/-
Lengths of tangent vectors under isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Speed

/-!
# Lengths and volumes under isometries

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.sum_coeff_sq_eq`: isometries keep the
  lengths of tangent vectors.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.volume_eq`: isometric metrics on one
  manifold have the same volume.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n}

/-- The coefficients of the image of a tangent vector under a map which turns the frames. -/
theorem coeff_mfderiv_eq {T' : MetricFrame I' N n} {j : N → M} {x : N}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, R i l • T.frame l (j x))
    (v : TangentSpace I' x) (l : Fin n) :
    T.coeff l (j x) (mfderiv I' I j x v) = ((fun i => T'.coeff i x v) ᵥ* R) l := by
  rw [← T.coeff_sum_smul (j x) ((fun i => T'.coeff i x v) ᵥ* R) l]
  congr 1
  conv_lhs => rw [← T'.sum_coeff_smul x v]
  refine (map_sum (mfderiv I' I j x) _ _).trans ?_
  simp only [map_smul, h, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **Isometries keep the lengths** of tangent vectors. -/
theorem IsIsometry.sum_coeff_sq_eq {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
    (h : T'.IsIsometry T j) {x : N} (hx : x ∈ j.source) (v : TangentSpace I' x) :
    ∑ i, T.coeff i (j x) (mfderiv I' I j x v) ^ 2 = ∑ i, T'.coeff i x v ^ 2 := by
  obtain ⟨R, hR, h1⟩ := h.exists_turn x hx
  simp only [coeff_mfderiv_eq h1, sq]
  show (fun i => T'.coeff i x v) ᵥ* R ⬝ᵥ (fun i => T'.coeff i x v) ᵥ* R =
    (fun i => T'.coeff i x v) ⬝ᵥ fun i => T'.coeff i x v
  rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1,
    Matrix.one_mulVec]

/-- **The volumes** of isometric metrics on one manifold are the same. -/
theorem IsIsometry.volume_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {T' : MetricFrame I M n} (h : T'.IsIsometry T (.refl M)) :
    T'.volume = T.volume := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  rw [← T.volume_regauge hS hm]
  exact congrArg frameVolume (isIdentification_refl_iff.1 h1)

end FurtherProofs.InstantonKnot.MetricFrame
