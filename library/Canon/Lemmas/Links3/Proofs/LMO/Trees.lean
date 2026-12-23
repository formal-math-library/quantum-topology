import Canon.Bridge.Proofs.LMO.Forest
import Canon.Lemmas.Jacobi.VogelLadder

/-!
# The trees of Le, Murakami and Ohtsuki

Some proofs build the element `T_{k+2}` on numbered legs by attaching one leg after the other to a
path; the official element is `LMO.tree`.  The two draw the legs on opposite sides of the path: the
element of the proofs is the official combination of trees with the opposite cyclic order at every
vertex, which is `(-1) ^ k` times the official element.

## Main results

* `Published3.Links.LMOTrees.combTree_eq_sum_opposite`
* `Published3.Links.LMOTrees.combTree_agreement`
* `Published3.Links.LMOTrees.treeOn_agreement`
-/

noncomputable section

open Jacobi

namespace Published3.Links.LMOTrees

/-- The graph with the opposite cyclic order at every trivalent vertex. -/
def opposite {V L : Type*} (D : Jacobi.Diagram V L) : Jacobi.Diagram V L :=
  D.conj (Diagram.slotsPerm L fun _ => Equiv.swap 0 2)

/-- Reversing the cyclic order at each of `k` vertices gives the sign `(-1) ^ k`. -/
theorem cls_opposite {R : Type*} [CommRing R] {k : ℕ} {L : Type*} [DecidableEq L]
    (D : Jacobi.Diagram (Fin k) L) : (opposite D).cls R = (-1 : R) ^ k • D.cls R := by
  rw [opposite, Diagram.cls_conj_slotsPerm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Equiv.Perm.sign_swap (by decide), ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- **The tree `T_{k+2}`.** The tree of the proofs is `(-1) ^ k` times the official one, in the same
space of graphs with `k + 2` legs. -/
theorem combTree_agreement (k : ℕ) :
    Canon.FiniteType.LMO.combTree R k =
      (-1 : R) ^ k • Space.legged R (Fin (k + 2)) (LMO.tree R k) :=
  LMO.combTree_other R k

/-- The tree of the proofs is the official combination of the trees `T_τ`, each with the opposite
cyclic order at every vertex. -/
theorem combTree_eq_sum_opposite (k : ℕ) :
    Canon.FiniteType.LMO.combTree R k = Space.legged R (Fin (k + 2))
      (∑ τ : Equiv.Perm (Fin k), algebraMap ℚ R ((-1) ^ LMO.tree.descents τ /
        ((k + 1) * (k.choose (LMO.tree.descents τ)))) • (opposite (LMO.tree.comb τ)).cls R) := by
  rw [combTree_agreement, LMO.tree, ← map_smul, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  rw [cls_opposite, smul_comm]

/-- **The trees on any number of legs.** On `k + 2` legs the tree of the proofs is `(-1) ^ k` times
the official one, and it is zero on fewer than two legs. -/
theorem treeOn_agreement :
    Canon.FiniteType.LMO.treeOn R 0 = 0 ∧ Canon.FiniteType.LMO.treeOn R 1 = 0 ∧
      ∀ k : ℕ, Canon.FiniteType.LMO.treeOn R (k + 2) =
        (-1 : R) ^ k • Space.legged R (Fin (k + 2)) (LMO.tree R k) :=
  ⟨rfl, rfl, combTree_agreement R⟩

end Published3.Links.LMOTrees
