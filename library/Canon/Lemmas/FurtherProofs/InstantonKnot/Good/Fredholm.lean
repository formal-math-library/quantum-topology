/-
The linearised equation at an instanton is a Fredholm operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Limits

/-!
# The linearised equation at instantons

The limits of an instanton are non-degenerate critical connections.  So the linearised equation with
gauge fixing is a Fredholm operator.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.isFredholm_sliceDeriv`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Datum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice] {A : ℝ × N.Slice → FormSpace}

/-- The linearised equation at an instanton over the cylinder of a datum. -/
private theorem SliceDatum.isFredholm_sliceDeriv (hN : N.term.IsRegular)
    (hA : N.term.IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) :
    (N.perturbation.sliceDeriv hA.isConnection hb hC 0).IsFredholm := by
  obtain ⟨s, s', hs⟩ := hA.exists_mem_withLimits hN
  let c : (Fin 0 → ℝ) → (ℝ × N.Slice → FormSpace) → Fin 0 → ℝ := fun _ _ => 0
  have hc := N.bundle.cylinder.theory.isCondition_of_subsingleton c
  have hf : N.bundle.cylinder.theory.IsField A := ⟨hA.isConnection, hb⟩
  have hz : ((N.family (Fin 0 → ℝ)).problem c).IsSolution (0, A) :=
    ⟨hf, funext fun p => (SliceDatum.equation_family_eq_zero_iff hA.isConnection 0 p).2 fun i =>
      hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i, rfl⟩
  obtain ⟨S, hS, hS'⟩ := (N.family (Fin 0 → ℝ)).exists_isSliceMap hc (z := (0, A)) hf
    (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  have hL := Family.isLinearization (z := (0, A)) hf hS' (hS.contDiffAt.differentiableAt (by simp))
  have h1 := isFredholm_comp_inr (Family.isFredholm_linearization (N.isAdapted_family _)
    (fun k => by rcases k with k | k <;> exact hN) hc hs hz hL)
  have h2 := Family.linearization_apply_zero (fun _ => rfl)
    (N.perturbation.family_term (0 : Fin 0 → ℝ)).symm hf.1 hL hf.2 hC
  have h3 := (FloerAnalysis.isFredholm_equiv_comp h1 (.refl ℝ _)
    (ContinuousLinearEquiv.prodUnique ℝ _ (Fin 0 → ℝ))).1
  exact (congrArg ContinuousLinearMap.IsFredholm
    (ContinuousLinearMap.ext fun J => (h2 J).symm)).mpr h3

end Datum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {B : ℝ × N → FormSpace}

/-- **The linearised equation at an instanton is a Fredholm operator.** -/
theorem SliceTerm.IsInstanton.isFredholm_sliceDeriv [ConnectedSpace N] (hS : S.IsRegular)
    (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    (S.line.sliceDeriv hB.isConnection hb hC 0).IsFredholm := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  exact SliceDatum.isFredholm_sliceDeriv (N := ⟨N, T, F, S⟩) hS hB hb hC

end FurtherProofs.InstantonKnot
