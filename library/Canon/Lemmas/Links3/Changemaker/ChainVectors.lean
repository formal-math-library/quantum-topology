/-
Chains of integer vectors and their Gram matrices.
-/
import Canon.Lemmas.Greene.VertexBasis.Chain
import Canon.Published3.Lisca.LinearLattice

/-!
# Chains of integer vectors

The Gram matrix of a list of integer vectors is that of a linear lattice when consecutive vectors
have the product `-1` and all others are orthogonal.

## Main results

* `Published3.gram_eq_linearLattice_iff`
* `Published3.chainPair_eq`: the numerator of a continued fraction.
-/

namespace Published3

open Matrix

/-- The products of the generators of a linear lattice. -/
theorem linearLattice_apply {n : ℕ} (a : Fin n → ℤ) (i j : Fin n) : Lisca.linearLattice a i j =
    if i = j then a i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp only [Lisca.linearLattice, Plumbing.Graph.linkingMatrix, neg_apply, of_apply,
    SimpleGraph.pathGraph_adj, Pi.neg_apply]
  split_ifs <;> simp

/-- The Gram matrix of a list of vectors is that of a linear lattice exactly when the list is a
chain. -/
theorem gram_eq_linearLattice_iff {κ : Type*} [Fintype κ] (x : List (κ → ℤ)) :
    (Matrix.of fun i j : Fin x.length => x[i] ⬝ᵥ x[j]) =
        (Lisca.linearLattice fun i : Fin x.length => x[i] ⬝ᵥ x[i]) ↔ Greene.IsChainList x := by
  constructor
  · intro h
    have h' (i j : ℕ) (hi : i < x.length) (hj : j < x.length) (hij : i < j) :
        x[i] ⬝ᵥ x[j] = if i + 1 = j then -1 else 0 := by
      have e := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
      rw [linearLattice_apply, if_neg (by simpa using hij.ne)] at e
      exact e.trans (if_congr (by simp; omega) rfl rfl)
    clear h
    induction x with
    | nil => trivial
    | cons v l ih =>
      refine ⟨fun y hy => ?_, fun y hy => ?_, ih fun i j hi hj hij => ?_⟩
      · obtain ⟨w, l, rfl⟩ : ∃ w m, l = w :: m := by
          cases l with
          | nil => simp at hy
          | cons w m => exact ⟨w, m, rfl⟩
        obtain rfl : w = y := by simpa using hy
        exact (h' 0 1 (by simp) (by simp) one_pos).trans (if_pos rfl)
      · obtain ⟨w, l, rfl⟩ : ∃ w m, l = w :: m := by
          cases l with
          | nil => simp at hy
          | cons w m => exact ⟨w, m, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show y ∈ l from hy)
        exact (h' 0 (j + 2) (by simp) (by simpa using hj) (by omega)).trans (if_neg (by omega))
      · exact (h' (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)).trans
          (if_congr (by omega) rfl rfl)
  · intro h
    ext i j
    rw [linearLattice_apply]
    refine (h.dotProduct_get i j i.2 j.2).trans ?_
    simp [Greene.norms, Fin.ext_iff]

/-- The two forms of the numerator of a continued fraction agree. -/
theorem chainPair_eq (a : List ℤ) : Plumbing.chainPair a = (Greene.num a, Greene.den a) := by
  induction a with
  | nil => simp [Plumbing.chainPair]
  | cons x l ih => rw [Greene.num_cons, Greene.den_cons, Plumbing.chainPair, ih]

end Published3
