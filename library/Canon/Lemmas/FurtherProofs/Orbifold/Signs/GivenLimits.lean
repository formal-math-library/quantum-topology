/-
Operators with any given limits at the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DiracEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# Operators with given limits

Let terms of order zero over the ends of a four-orbifold be given whose operators over the cylinders
are isomorphisms.  The operators over the orbifold with these limits are glued from each other and
from operators over the cylinders.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasEnds_operators`: **the operators with given
  limits**.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (HasEnds ImaginaryForm IsMoving IsOperatorClass IsSplitting core corner
  imaginaryPair imaginaryPair_imaginarySymbol imaginarySymbol_zero isDiracSymbol_imaginarySymbol)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {κ : Type*}

variable {F : QuaternionBundle T} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε)

variable [Fintype κ]

/-- Some operator with given limits is invertible, with further unknowns and equations. -/
private theorem exists_isInvertible_operators {β : ∀ k, (N k).ZeroTerm}
    (hβ : ∀ k, ((N k).line (.const ℝ (β k))).IsInvertible) :
    ∃ (p q : ℕ) (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
      corner S ∈ W.operators β ∧ S.IsInvertible := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have h1 := F.isParallelSymbol_imaginarySymbol.exists_isInvertible_endClass
    (Φ := fun k => (W.toEnd k).toEnd) (F₁ := fun k => (N k).bundle.imaginaryPairs)
    (G := fun k => (N k).bundle.cylinder.imaginaryForms) (b := β)
    isDiracSymbol_imaginarySymbol W.isEndSystem
    (fun k => by exact (W.toEnd k).isSliceBundle_imaginaryValues)
    (fun p => congrArg imaginaryPair (imaginarySymbol_zero p))
    (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _)
    (fun k => (N k).bundle.isParallel_imaginaryPair) fun k => by
      have h2 := hβ k
      rw [W.line_eq k] at h2
      exact h2
  unfold operators
  simp only [W.line_eq]
  exact h1

variable [DecidableEq κ]

/-- **The operators with given limits** are glued from each other and from operators over the
cylinders. -/
theorem hasEnds_operators {𝓛 : κ → Type*} {β : ∀ k, 𝓛 k → (N k).ZeroTerm}
    (hβ : ∀ k s, ((N k).line (.const ℝ (β k s))).IsInvertible) :
    HasEnds atTop W.pieces (fun k a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      (fun x => W.operators fun k => β k (x k)) fun k s t => (N k).lines (ε k) (β k s) (β k t) := by
  rcases isEmpty_or_nonempty (∀ k, 𝓛 k) with _ | ⟨⟨x⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · obtain ⟨p, q, S, hS, i⟩ := W.exists_isInvertible_operators fun k => hβ k (x k)
    exact W.areEndCuts.hasEnds (D := F.principalPart)
      (K := fun k s => (N k).line (.const ℝ (β k s))) (fun k => W.hasCylinder_line k (hβ k))
      (x := x) hS i

omit [DecidableEq κ] in
theorem isOperatorClass_operators {β : ∀ k, (N k).ZeroTerm}
    (hβ : ∀ k, ((N k).line (.const ℝ (β k))).IsInvertible) : IsOperatorClass (W.operators β) := by
  classical
  have h := W.hasEnds_operators (𝓛 := fun _ => Unit) (β := fun k _ => β k) fun k _ => hβ k
  exact h.isOperatorClass fun _ => ()

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
