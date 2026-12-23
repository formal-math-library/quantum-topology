/-
Ordered tame Morse functions on a manifold with standard ends and the steps between them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart

/-!
# Ordered functions and their steps

On a four-manifold with standard ends a tame Morse function is ordered if the critical values of
index at most one are negative, those of index two lie between zero and one and the others exceed
one.  A step is a tame path of ordered functions or an inserted birth between two ordered ones.

## Main definitions

* `HandleCalculus.Ends.IsOrdered`: ordered tame Morse functions;
* `HandleCalculus.Ends.IsOrderedStep`: the steps.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (E : Ends 4 M)

/-- A tame Morse function with critical values ordered by the class of the index, separated by
zero and one. -/
structure IsOrdered (f : M → ℝ) : Prop where
  /-- It is a tame Morse function. -/
  isMorse : E.IsMorse f
  /-- The index at most one lies below zero. -/
  low : ∀ p i e, IsAdaptedChart (n := 4) f p i e → i ≤ 1 → f p < 0
  /-- The index two lies between zero and one. -/
  middle : ∀ p e, IsAdaptedChart (n := 4) f p 2 e → 0 < f p ∧ f p < 1
  /-- The index at least three lies above one. -/
  high : ∀ p i e, IsAdaptedChart (n := 4) f p i e → 3 ≤ i → 1 < f p

/-- A tame path of ordered functions, or a birth inserted in one ordered function which gives
another. -/
def IsOrderedStep (f g : M → ℝ) : Prop :=
  (∃ H : ℝ → M → ℝ, E.IsTameFamily H ∧ (∀ t ∈ Icc (0 : ℝ) 1, E.IsOrdered (H t)) ∧
    H 0 = f ∧ H 1 = g) ∨
  (E.IsOrdered f ∧ E.IsOrdered g ∧ ∃ (j : ℕ) (a c : ℝ)
    (ψ : OpenPartialHomeomorph M (BirthModel.Space 3)), IsBirth f g j a c ψ)

end Ends

end HandleCalculus

end
