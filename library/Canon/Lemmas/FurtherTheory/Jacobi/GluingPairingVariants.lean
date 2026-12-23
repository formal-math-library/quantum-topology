import Canon.Lemmas.Jacobi.TangleSpace

/-!
# A variant of the class of a glued diagram

The class of a diagram with the cyclic order reversed at some vertices.
-/

noncomputable section

namespace FurtherTheory.GluingPairing

open Jacobi

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The class of a diagram with the cyclic order reversed at each vertex of a list. -/
def reversedClass : (G : TangleDiagram S) → List G.V → TangleSpace k κ
  | G, [] => TangleSpace.of k κ G
  | G, v :: l => reversedClass (G.swapSlots v 1 2) l
termination_by _ l => l.length
decreasing_by all_goals exact Nat.lt_succ_self _

/-- Each reversal of a cyclic order changes the sign of the class. -/
theorem reversedClass_eq : ∀ (n : ℕ) (G : TangleDiagram S) (l : List G.V), l.length = n →
    reversedClass k κ G l = (-1 : k) ^ n • TangleSpace.of k κ G
  | 0, G, [], _ => by rw [reversedClass, pow_zero, one_smul]
  | n + 1, G, v :: l, h => by
    rw [reversedClass, reversedClass_eq n (G.swapSlots v 1 2) l (Nat.succ_injective h),
      TangleSpace.of_swapSlots G v (by decide), pow_succ, smul_neg, mul_neg, mul_one, neg_smul]

end FurtherTheory.GluingPairing

end
