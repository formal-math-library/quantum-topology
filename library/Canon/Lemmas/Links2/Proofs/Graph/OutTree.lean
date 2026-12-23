/-
In-trees of a digraph with two edges out of every vertex.
-/
import Canon.Lemmas.Combinatorics.OutTreePolynomial
import Canon.Published2.Graph.MatrixTree

/-!
# Digraphs with two edges out of every vertex

The proofs give a digraph by the targets `tgt c v` of two edges out of every vertex `v`, and use its
trees directed towards a root and a Laplacian matrix with the weights out of the vertices.  The
official rooted trees are directed away from the root, and the official Laplacian matrix has the
weights into the vertices.  So the notions agree after all edges have been reversed.

## Main results

* `Published2.Links.OutTree.isInTree_iff`: the trees.
* `Published2.Links.OutTree.laplacian_eq`: the Laplacian matrices.
-/

open Finset Published2.DirectedMultigraph

namespace Published2.Links.OutTree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A choice `φ` of one of the two edges at every vertex other than `r` is an in-tree at `r` in the
sense of `OutTree.IsInTree` exactly when the chosen edges, reversed, are an official rooted tree
with the root `r`.  This holds for all pairs of maps `tgt`. -/
theorem isInTree_iff (tgt : Bool → V → V) (r : V) (φ : {v // v ≠ r} → Bool) :
    _root_.OutTree.IsInTree tgt r φ ↔
      IsRootedTree (fun e : V × Bool => tgt e.2 e.1) Prod.fst r
        (univ.image fun u : {v // v ≠ r} => (u.1, φ u)) := by
  have hcard : (univ.image fun u : {v // v ≠ r} => (u.1, φ u)).card + 1 = Fintype.card V := by
    rw [card_image_of_injective _ fun u v h => Subtype.ext (congrArg Prod.fst h), card_univ,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨r⟩)
  rw [_root_.OutTree.isInTree_iff, IsRootedTree, and_iff_right hcard]
  refine forall_congr' fun v => ⟨?_, fun h => ?_⟩
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero =>
      rw [show v = r from hk]
    | succ k ih =>
      by_cases hv : v = r
      · rw [hv]
      · refine (ih _ hk).tail ⟨(v, φ ⟨v, hv⟩), mem_image.2 ⟨⟨v, hv⟩, mem_univ _, rfl⟩, ?_, rfl⟩
        exact (_root_.OutTree.step_coe φ ⟨v, hv⟩).symm
  · induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      obtain ⟨u, -, rfl⟩ := mem_image.1 he
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply, _root_.OutTree.step_coe]⟩

/-- The Laplacian matrix `OutTree.laplacian` of the digraph with the edges from `v` to `tgt c v` is
the transpose of the official Laplacian matrix of the digraph with all edges reversed, for all pairs
of maps `tgt` and all weights. -/
theorem laplacian_eq {R : Type*} [CommRing R] (tgt : Bool → V → V) (w : Bool → R) :
    _root_.OutTree.laplacian tgt w =
      (directedLaplacian (fun e : V × Bool => tgt e.2 e.1) Prod.fst fun e => w e.2).transpose := by
  ext u v
  rw [Matrix.transpose_apply, _root_.OutTree.laplacian, directedLaplacian, Matrix.of_apply,
    Matrix.of_apply]
  have key : ∀ p : V → Prop, [DecidablePred p] →
      ∑ e : V × Bool with p (tgt e.2 e.1) ∧ e.1 = u, w e.2 =
        ∑ c, if p (tgt c u) then w c else 0 := by
    intro p _
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single u fun x hx => by simp [hx]]
    simp
  rw [key (· ≠ u), key (· = v)]
  by_cases h : u = v
  · subst h
    simp only [↓reduceIte]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : tgt c u = u <;> simp [hc]
  · rw [if_neg (Ne.symm h), ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : tgt c u = v <;> simp [hc, h]

end Published2.Links.OutTree
