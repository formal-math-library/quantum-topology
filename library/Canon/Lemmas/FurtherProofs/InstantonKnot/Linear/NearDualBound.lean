/-
Lower bounds for the adjoint of the linearised equation at connections with a near transform.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound

/-!
# Dual bounds and compact sets

A lower bound for the adjoint of the linearised equation at a connection gives one on a compact set
for all connections with a transform which is near on a larger compact set.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.exists_of_near`
-/

open scoped Manifold ContDiff NNReal
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {B : M → FormSpace}
  {c : ℝ≥0}

/-- **The dual bound on a compact set** for the connections with a near transform. -/
theorem HasDualBound.exists_of_near (h : P.HasDualBound B univ c) (hB : F.IsConnection B)
    {K : Set M} (hK : IsCompact K) : ∃ (L : Set M) (δ : ℝ), IsCompact L ∧ 0 < δ ∧
      ∀ A, F.IsConnection A → (∃ g ∈ F.gaugeGroup, ∀ x ∈ L, ‖F.gaugeTransform g A x - B x‖ ≤ δ) →
        P.HasDualBound A K (2 * c) := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact hK
  set κ : ℝ≥0 := 32 + P.majorant.bound ^ 2
  have hδ : c * (κ * (2 * (c * κ + 1))⁻¹) ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos, one_mul,
      mul_comm]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  exact ⟨L ∪ K, _, hL.union hK, NNReal.coe_pos.2 (by positivity), fun A hA ⟨g, hg, hgA⟩ =>
    (h.of_near hB (hA.gaugeTransform hg) (subset_univ K) subset_union_right
      (fun f h hfh => hPL f h (hfh.mono subset_union_left)) hgA hδ).of_gaugeTransform hA hg⟩

end FurtherProofs.InstantonKnot.Perturbation
