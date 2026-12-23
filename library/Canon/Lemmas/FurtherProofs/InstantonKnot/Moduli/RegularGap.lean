/-
Connections at which the equation is regular are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap

/-!
# Regular connections over closed manifolds

The linearised equation contains the gauge fixing.  So over a closed four-manifold no section is
parallel for a connection at which the linearised equation is onto.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.exists_hasGap`: the covariant
  derivative has a gap.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.mem_irreducibles`: **the connection is
  irreducible**.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

namespace Perturbation.IsRegularPoint

variable [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {A : M → FormSpace} {k : ℕ} (h : P.IsRegularPoint k A)
include h

/-- **The covariant derivative has a gap** at regular connections. -/
theorem exists_hasGap [SigmaCompactSpace M] (hA : F.theory.IsField A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) : ∃ D, F.HasGap A D :=
  have h1 : P.IsOntoAt A := ⟨hA.1, hA.2, fun _ hC => (h.isFredholm_sliceDeriv hA.1 hA.2 hC).2.1⟩
  (h1.exists_hasDualBound hC).imp fun _ h => h.hasGap hA.1

/-- **Regular connections over a closed manifold are irreducible.** -/
theorem mem_irreducibles [CompactSpace M] (hA : F.IsConnection A) : A ∈ F.irreducibles := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨D, hD⟩ := h.exists_hasGap ⟨hA, (isCompact_range hA.1.continuous_norm).bddAbove.imp
    fun _ h x => h ⟨x, rfl⟩⟩ (F.imaginaryForms.isEmbedded hC)
  exact ⟨hA, hD.isIrreducible⟩

end Perturbation.IsRegularPoint

end FurtherProofs.InstantonKnot
