/-
Bundles of complex lines which are compared by a matrix.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine

/-!
# Changes of lines

Two fields of complex lines have isomorphic bundles if a fixed matrix does not map any of the lines
to the complement of the corresponding one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_isCovered_of_mul_mul_ne_zero`:
  isomorphisms over partial diffeomorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.of_mul_mul_ne_zero`: a bundle belongs to
  other lines.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m m' : ℕ} {T : MetricFrame I M n} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {F : QuaternionBundle T}

/-- Bundles are isomorphic over a partial diffeomorphism if a matrix compares the lines. -/
theorem exists_isCovered_of_mul_mul_ne_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n}
    {F' : QuaternionBundle T'} {P' : N → Matrix (Fin m') (Fin m') ℂ} (h' : F'.IsOfLine P')
    (h : F.IsOfLine P) {j : OpenPartialHomeomorph N M} (hj : ContMDiffOn I' I ∞ j j.source)
    {A : Matrix (Fin m') (Fin m) ℂ} (hA : ∀ x ∈ j.source, P' x * A * P (j x) ≠ 0) :
    ∃ W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F'.IsCovered F.toMetricBundle j W := by
  obtain ⟨U, hU⟩ := h.exists_isLineBy
  obtain ⟨U', hU'⟩ := h'.exists_isLineBy
  exact ⟨_, hU'.lineMap_trans_mul hU, hU'.isCovered_lineMap hU hj hA⟩

/-- **The bundle belongs to other lines** if a matrix compares them. -/
theorem of_mul_mul_ne_zero [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (h : F.IsOfLine P) {P' : M → Matrix (Fin m') (Fin m') ℂ} (h' : IsLineField I P')
    {A : Matrix (Fin m) (Fin m') ℂ} (hA : ∀ x, P x * A * P' x ≠ 0) : F.IsOfLine P' := by
  obtain ⟨T', F', -, hF'⟩ := h'.exists_isOfLine T
  obtain ⟨W, hW, hc⟩ := h.exists_isCovered_of_mul_mul_ne_zero hF' (j := .refl M)
    contMDiff_id.contMDiffOn fun x _ => hA x
  exact hF'.of_isCovered hW rfl contMDiff_id hc

end FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine
