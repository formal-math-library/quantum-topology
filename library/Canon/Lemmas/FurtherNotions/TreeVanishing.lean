/-
The tree part of the integral from an associator and the vanishing of Milnor's invariants.
-/
import Canon.Lemmas.FurtherNotions.TreeLogarithm

/-!
# Vanishing of the tree part of the integral from an associator

For every Drinfeld associator the first trees of the integral of a string link appear in the degree
given by the length of its first Milnor invariants.

## Main results

* `FurtherNotions.forall_isMilnorInvariant_zero_iff`: the equivalence.
-/

open Jacobi Kontsevich

namespace FurtherNotions

attribute [local instance 2000] colourRing colourAlgebra

/-- The integral `Z` of a string link for a Drinfeld associator has a series of coloured trees and
forests, with the constant term `1`.  Its logarithm for disjoint union vanishes below the degree `k`
exactly when the Milnor invariants of length at most `k` do. -/
theorem forall_isMilnorInvariant_zero_iff {m k : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}
    (hT : T.IsStringLink p) {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit} (hb : b.length = m) :
    (∃ z : GradedCompletion (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk)),
      ∀ n, Submodule.Quotient.mk (GradedCompletion.component _ n z) =
        treeReduction (bracketedIntegral hφ hT hb 0) n) ∧
    ∀ z : GradedCompletion (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk)),
      (∀ n, Submodule.Quotient.mk (GradedCompletion.component _ n z) =
        treeReduction (bracketedIntegral hφ hT hb 0) n) →
      GradedCompletion.component _ 0 z = 1 ∧
        ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
            hT.IsMilnorInvariant I j 0) ↔
          ∀ d, 1 ≤ d → d < k →
            GradedCompletion.component _ d (GradedCompletion.log z) ∈
              TangleSpace.cyclePart ℚ (fun _ : Fin m => SiteKind.asterisk)) :=
  ⟨exists_mk_component_eq_treeReduction _, fun _ hz =>
    ⟨component_zero_eq_one_of_mk_eq_treeReduction component_zero_bracketedIntegral (hz 0),
      (forall_component_log_mem_cyclePart_iff hz).symm⟩⟩

end FurtherNotions
