/-
The dimension of the solutions on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.NoEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# The dimension on closed four-manifolds

For a family of metrics and perturbations on a closed four-manifold the dimension at each connection
is the index of the deformation operator of any connection for one metric, and the number of
parameters.

## Main result

* `FurtherProofs.InstantonKnot.Family.hasDimension_index`: the dimension.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A A₀ : M → FormSpace} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The dimension on a closed four-manifold** does not depend on the connection, the metric and
the perturbation. -/
theorem Family.hasDimension_index (P : Family F Λ) {l : Λ} (hl : ∀ x, ((P.metric l).toFun x).PosDef)
    (hA : F.IsConnection A) (hA₀ : F.IsConnection A₀) (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K) :
    (P.problem fun _ _ => ()).HasDimension (l, A)
      ((F.deformationOperator hA₀ hb₀).toLinearMap.index + finrank ℝ Λ) := by
  obtain ⟨B, hB⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hB
  have hc := F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()
  have hb {B : M → FormSpace} (hB : F.forms.IsSmooth B) : ∃ K, ∀ x, ‖B x‖ ≤ K :=
    (isCompact_range hB.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩
  have h1 := F.noEnds.hasDimension (P := P) (x := fun k => k.elim) (R := 0) ⟨0, fun k => k.elim⟩
    (fun k => k.elim) hA₀ (fun k => k.elim) hb₀ hC ⟨hA, hb hA.1⟩
    (.of_isNear ⟨(hA.1.sub hA₀.1).memLp 2 (.of_compactSpace _), hb (hA.1.sub hA₀.1)⟩) hl hc
    (exists_isLinearization hc ⟨hA, hb hA.1⟩ hC)
  have h2 : P.fixedTerm.HasCompactDomain := ⟨univ, isCompact_univ, fun f h hf =>
    congrArg P.fixedTerm.majorant.toFun ((eqOn_univ f h).1 hf)⟩
  have h3 : P.fixedTerm.sliceDeriv hA₀ hb₀ hC 0 =
      F.deformationOperator hA₀ hb₀ + P.fixedTerm.jetDeriv hA₀ hC 0 := by
    simp [Perturbation.sliceDeriv]
  have h4 : (F.deformationOperator hA₀ hb₀).IsFredholm :=
    (F.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace isDiracSymbol_imaginarySymbol
      _).1
  rwa [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero, h3,
    (FloerAnalysis.isFredholm_add_compact h4 (h2.isCompactOperator_jetDeriv hA₀ hC)).2] at h1

end FurtherProofs.InstantonKnot
