/-
Equations with insertions in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# General position

A solution at which some of the conditions of insertions hold belongs to a stratum.  Its expected
dimension is the index of the linearised equation less two for each condition.  In general position
the strata of negative expected dimension are empty, and the solutions at which all conditions hold
are regular if their expected dimension is zero.

## Main definitions

* `FurtherProofs.PropertyP.IsInGeneralPosition he P C`
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
  {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Perturbation (I := I) e q) (C : Insertions e G ι κ ℂ)

/-- **General position**: the index of the linearised equation at a bounded solution is at least
twice the number of the conditions which hold, and if it is twice the number of all conditions and
all of them hold, then the solution is regular. -/
structure IsInGeneralPosition : Prop where
  two_mul_card_le {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {J : Finset ι}
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} : IsSolution he P A →
    (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsLinearization he P A D →
      (∀ i ∈ J, x i ∈ C.domain i ∧ C.value q A x i = 0) → 2 * (J.card : ℤ) ≤ D.toLinearMap.index
  isRegularInsertion {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} : IsSolution he P A →
    (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsLinearization he P A D → (∀ i, x i ∈ C.domain i) →
      C.value q A x = 0 → D.toLinearMap.index = 2 * (Fintype.card ι : ℤ) →
        IsRegularInsertion he P C A x

end FurtherProofs.PropertyP
