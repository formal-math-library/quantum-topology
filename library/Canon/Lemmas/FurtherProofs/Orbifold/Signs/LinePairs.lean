/-
Operators over the cylinder of an orbifold as evolution operators on pairs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceLabels

/-!
# Operators over the cylinder as evolution operators on pairs

A one-form over the cylinder `ℝ × N` is a path of pairs of a function and a one-form over `N`.  So
an operator of first order on one-forms over the cylinder is an evolution operator on pairs.

## Main results

* `FurtherProofs.Orbifold.evolution_toPairJets`: the evolution operators.
* `FurtherProofs.Orbifold.SliceDatum.toPairs_line`: the operators with limits.
* `FurtherProofs.Orbifold.SliceDatum.isInvertible_line`: isomorphisms.
-/

open scoped BoundedContinuousFunction Quaternion
open MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm hessianSymbol imaginaryPair imaginaryPair_imaginarySymbol
  imaginarySymbol imaginarySymbol_zero)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- **Operators on one-forms over the cylinder** are evolution operators on pairs. -/
theorem evolution_toPairJets {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
    [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} {b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    {L : Lp (ImaginaryForm 4) 2 T.cylinder.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (h : ∀ f, toPairs T (L f) = F.imaginaryPairs.sliceTerm b (toPairs T f))
    (K : F.cylinder.imaginaryForms.jets) :
    F.imaginaryPairs.evolution (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) b
      (F.toPairJets K) =
        toPairs T (F.cylinder.imaginaryForms.diracOperator imaginarySymbol L K) := by
  refine Eq.symm ((congrArg (toPairs T) (MetricBundle.diracOperator_eq_add K)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ((h _).trans (congrArg
      (F.imaginaryPairs.sliceTerm b) (QuaternionBundle.jetValue_toPairJets K).symm)))))
  exact IsParallel.compLpL_diracOperator (T := T.cylinder) (F := F.cylinder.imaginaryForms)
    (F' := F.imaginaryPairs.cylinder)
    (ρ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (σ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (Φ := F.toPairJets.toContinuousLinearMap) F.isParallel_imaginaryPair
    (fun i p => Fin.cases (congrArg imaginaryPair (imaginarySymbol_zero p))
      (fun i => imaginaryPair_imaginarySymbol i p) i)
    (fun _ _ => QuaternionBundle.isJet_toPairJets) K

namespace SliceDatum

variable {N : SliceDatum I}

/-- The operators over the cylinder as evolution operators on pairs. -/
theorem toPairs_line (b : ℝ →ᵇ N.ZeroTerm) (J : N.bundle.cylinder.imaginaryForms.jets) :
    toPairs N.frame (N.line b J) = N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) b (N.bundle.toPairJets J) :=
  (evolution_toPairJets (fun _ => (toPairs N.frame).apply_symm_apply _) J).symm

/-- The operators over the cylinder are isomorphisms if the evolution operators on pairs are so. -/
theorem isInvertible_line {b : ℝ →ᵇ N.ZeroTerm} (hb : (N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) b).IsInvertible) :
    (N.line b).IsInvertible := by
  have h1 : N.line b = ((toPairs N.frame).symm : _ →L[ℝ] _) ∘L N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) b ∘L
        (N.bundle.toPairJets : _ →L[ℝ] _) := ContinuousLinearMap.ext fun J =>
    ((toPairs N.frame).symm_apply_apply _).symm.trans
      (congrArg (toPairs N.frame).symm (toPairs_line b J))
  rw [h1]
  exact .comp ⟨_, rfl⟩ (.comp hb ⟨_, rfl⟩)

end SliceDatum

end FurtherProofs.Orbifold
