/-
Connections with a gap on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Green

/-!
# Connections with a gap

Over a closed manifold no imaginary section is parallel for a connection whose covariant derivative
has a gap.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.isIrreducible`: the theorem.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {C : ℝ≥0}

/-- **Connections with a gap on closed manifolds are irreducible.** -/
theorem QuaternionBundle.HasGap.isIrreducible (h : F.HasGap A C) : F.IsIrreducible A :=
  fun φ hφ hφ' h0 => by
    have h1 := h φ ⟨hφ, .of_compactSpace φ, hφ'⟩
    rw [h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff hφ.stronglyMeasurable.aestronglyMeasurable two_ne_zero] at h1
    exact funext fun y => norm_eq_zero.1 (congrFun ((hφ.continuous_norm.ae_eq_iff_eq T.volume
      continuous_const).1 (h1.mono fun y hy => by simp [hy])) y)

end FurtherProofs.InstantonKnot
