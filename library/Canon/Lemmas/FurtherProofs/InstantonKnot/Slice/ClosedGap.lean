/-
Connections without parallel sections on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Poincare
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# Connections without parallel sections on closed manifolds

Let a connection on a closed manifold have no parallel imaginary sections.  Then its covariant
derivative bounds imaginary sections in `L²`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Connections without parallel sections on closed manifolds have a gap.** -/
theorem IsConnection.exists_hasGap (hA : F.IsConnection A)
    (h0 : ∀ φ, F.IsTest φ → F.covForm A φ = 0 → φ = 0) : ∃ C : ℝ≥0, F.HasGap A C := by
  have hr (p : ℍ[ℝ]) : innerₗ ℍ[ℝ] 1 p = p.re := by simp [Quaternion.inner_def]
  obtain ⟨C, hC⟩ := MetricBundle.exists_eLpNorm_le (F.recentre hA.1).isParallel_re
    fun φ hφ h1 hφ0 => h0 φ ⟨hφ, HasCompactSupport.of_compactSpace φ, fun x => (hr _).symm.trans
      (h1 x)⟩ (by rw [← gradient_recentre hA.1, hφ0])
  exact ⟨C, fun φ hφ => by
    rw [← gradient_recentre hA.1]
    exact hC φ hφ.isSmooth fun x => (hr _).trans (hφ.re_eq_zero x)⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
