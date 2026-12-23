import Canon.Lemmas.FurtherProofs.SeidelSmith.ComplexLevelSet
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily

/-!
# The fibres of the slice over distinct points as Kähler manifolds

The fibre over a configuration of distinct points is a regular zero set, so it is a complex
manifold of dimension `2n` whose inclusion into the slice is a closed Kähler embedding.

## Main results

* `SeidelSmith.regularZeros_fibre`, `SeidelSmith.exists_isKahlerEmbedding_fibre`.
-/

open Set Module Manifold SymplecticKhovanov EmbeddedKahler FurtherProofs.SeidelSmith
open scoped Manifold ContDiff

namespace SeidelSmith

variable {n : ℕ} {μ : Fin (2 * n) → ℂ}

/-- The fibre over distinct points is a regular zero set. -/
theorem regularZeros_fibre (hn : 1 ≤ n) (hμ : Function.Injective μ) :
    RegularZeros (fibre n μ) fun y => fibreEquation n (μ, y) where
  mem_iff := mem_fibre_iff_fibreEquation hn μ
  contDiff := (contDiff_fibreEquation n).comp (contDiff_const.prodMk contDiff_id)
  surjective_fderiv y hy :=
    surjective_fderiv_fibreEquation hn hμ ((mem_fibre_iff_fibreEquation hn μ y).1 hy)

/-- The dimensions of the slice, of the fibre and of the base. -/
theorem finrank_slice_eq_add (n : ℕ) :
    finrank ℂ (Slice n) = 2 * n + finrank ℂ (Fin (2 * n - 1) → ℂ) := by
  rw [finrank_slice, finrank_fin_fun]

/-- **The fibre over distinct points is a closed Kähler submanifold of the slice.** -/
theorem exists_isKahlerEmbedding_fibre (hn : 1 ≤ n) (hμ : Function.Injective μ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin (2 * n) → ℂ) M)
      (_ : IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M) (_ : IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M)
      (ι : M → Slice n), IsKahlerEmbedding (d := 2 * n) ι ∧ range ι = fibre n μ := by
  have h := regularZeros_fibre hn hμ
  have hE := finrank_slice_eq_add n
  exact ⟨fibre n μ, inferInstance, h.chartedSpace hE, h.isManifold_complex hE, h.isManifold hE,
    Subtype.val, h.isKahlerEmbedding hE, Subtype.range_val⟩

end SeidelSmith
