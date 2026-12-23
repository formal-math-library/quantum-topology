/-
The comb of the proofs and the tree of Le, Murakami and Ohtsuki for the identity permutation.
-/
import Canon.Bridge.Proofs.LMO.Forest
import Canon.LMO.CircleTree
import Canon.Lemmas.LMO.SpineEdges

/-!
# The comb with numbered legs

The proofs build the comb with `k + 2` legs one vertex at a time, `Canon.FiniteType.LMO.comb`.  It
is the tree `T_τ` of Le, Murakami and Ohtsuki for the identity permutation `τ`, officially
`LMO.spineTree`, with the opposite cyclic order at each of its `k` trivalent vertices.  By the
antisymmetry relation the two classes differ by the sign `(-1) ^ k`.

## Main statements

* `Published2.Links.LMO.comb_eq_cls_graph`: the comb over any commutative ring.
* `Published2.Links.LMO.comb_eq_spineTree`: the comb over the complex numbers.
-/

open Jacobi (Space)

namespace Published2.Links.LMO

/-- Over every commutative ring the comb of the proofs with `k + 2` legs is `(-1) ^ k` times the
class of the official tree of the identity permutation. -/
theorem comb_eq_cls_graph (R : Type) [CommRing R] (k : ℕ) :
    Canon.FiniteType.LMO.comb R k =
      (-1 : R) ^ k • Space.legged R (Fin (k + 2))
        ((_root_.LMO.spineTree.graph (1 : Equiv.Perm (Fin k))).cls R) := by
  rw [_root_.LMO.comb_other, _root_.LMO.comb_eq_of_pair 1
    (fun i => _root_.LMO.spineTree.graph_pair_ends 1 (Sum.inl i) false)
    (fun j => _root_.LMO.spineTree.graph_pair_ends 1 (Sum.inr j) false)]

/-- **The comb.**  Over the complex numbers the comb of the proofs with `k + 2` legs is `(-1) ^ k`
times the official tree `T_τ` for the identity permutation `τ` of `k` points. -/
theorem comb_eq_spineTree (k : ℕ) :
    Canon.FiniteType.LMO.comb ℂ k =
      (-1 : ℂ) ^ k • Space.legged ℂ (Fin (k + 2))
        (_root_.LMO.spineTree (1 : Equiv.Perm (Fin k))) :=
  comb_eq_cls_graph ℂ k

end Published2.Links.LMO
