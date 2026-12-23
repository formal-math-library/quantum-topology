/-
The positive braid monoid of the two parts of the library: complements, length, reversal and runs.
-/
import Canon.Coxeter.TitsConjecture
import Canon.Other.Proofs.Lemmas.Braid.Garside.Classical
import Canon.Published.Braid.Reversal
import Canon.Published3.Braid.PositiveBraid
import Canon.Published3.Braid.WordComplement
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The positive braid monoid in the two parts of the library

The presentations of the positive braid monoid in the two parts of the library have the same generators and
relations. The isomorphism that matches the generators matches the complements of two generators,
the length, the reversal and the ascending runs.

## Main definitions

* `Published3.Links.PositiveMonoid.monoidEquiv`: the isomorphism.

## Main statements

* `Published3.Links.PositiveMonoid.adj_iff`, `Published3.Links.PositiveMonoid.far_iff`: neighbouring
  and distant generators.
* `Published3.Links.PositiveMonoid.complement_eq`: the complement words.
* `Published3.Links.PositiveMonoid.monoidEquiv_mk_word`,
  `Published3.Links.PositiveMonoid.length_monoidEquiv`,
  `Published3.Links.PositiveMonoid.rev_monoidEquiv`,
  `Published3.Links.PositiveMonoid.monoidEquiv_ascendingRun`: complements, length, reversal, runs.
-/

noncomputable section

namespace Published3.Links.PositiveMonoid

variable {n : ℕ}

/-- The entries of the Coxeter matrix of type `A`. -/
theorem typeA_apply {m : ℕ} (a b : Fin m) :
    CoxeterMatrix.A m a b =
      if a = b then 1 else if (b : ℕ) + 1 = a ∨ (a : ℕ) + 1 = b then 3 else 2 :=
  rfl

/-- Two generators have neighbouring indices exactly when the indices are adjacent in the path
graph. -/
theorem adj_iff (a b : Fin (n - 1)) :
    Canon.PositiveBraidMonoid.Adj a b ↔ (SimpleGraph.pathGraph (n - 1)).Adj a b :=
  SimpleGraph.pathGraph_adj.symm

/-- Two generators have indices at least two apart exactly when the indices are adjacent in the
commutation graph of the Coxeter matrix of type `A`. -/
theorem far_iff (a b : Fin (n - 1)) :
    Canon.PositiveBraidMonoid.Far a b ↔ (CoxeterMatrix.A (n - 1)).commutationGraph.Adj a b := by
  change (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a ↔ CoxeterMatrix.A (n - 1) a b = 2
  rw [typeA_apply]
  split_ifs with h1 h2
  · simp [h1]
  · simp only [Nat.reduceEqDiff, iff_false]
    omega
  · have := Fin.val_ne_of_ne h1
    simp only [iff_true]
    omega

/-- The word that completes a generator to the least common multiple with another one is the word
that the complement of the Coxeter matrix of type `A` gives for their indices. -/
theorem complement_eq (a b : Fin (n - 1)) :
    Canon.PositiveBraidMonoid.complement a b =
      (artinComplement (CoxeterMatrix.A (n - 1))).word a b := by
  change _ = FreeMonoid.ofList
    (CoxeterMatrix.alternatingWordFrom b a (CoxeterMatrix.A (n - 1) a b - 1))
  rw [Canon.PositiveBraidMonoid.complement, typeA_apply]
  simp only [or_comm (a := (a : ℕ) + 1 = b)]
  split_ifs <;> rfl

/-- The homomorphism from the positive braid monoid of the other part of the library that matches the
generators. -/
def ofOther (n : ℕ) : Canon.PositiveBraidMonoid n →* Braid.PositiveBraidMonoid n :=
  PresentedMonoid.lift (rels := Canon.PositiveBraidRel n) Braid.PositiveBraidMonoid.σ (by
    intro u v h
    cases h with
    | comm h => simpa using Braid.PositiveBraidMonoid.σ_comm h
    | braid h => simpa using Braid.PositiveBraidMonoid.σ_braid h)

/-- The positive braid monoids of the two parts of the library are isomorphic, by the isomorphism that sends
each generator to the generator with the same index. -/
def monoidEquiv (n : ℕ) : Braid.PositiveBraidMonoid n ≃* Canon.PositiveBraidMonoid n :=
  MonoidHom.toMulEquiv
    (Braid.PositiveBraidMonoid.lift Canon.PositiveBraidMonoid.σ
      (fun _ _ h => PresentedMonoid.mk_eq_mk_of_rel (.comm h))
      fun _ _ h => PresentedMonoid.mk_eq_mk_of_rel (.braid h))
    (ofOther n) (Braid.PositiveBraidMonoid.hom_ext fun _ => rfl)
    (PresentedMonoid.ext _ fun _ => rfl)

/-- The generators correspond. -/
@[simp]
theorem monoidEquiv_σ (i : Fin (n - 1)) :
    monoidEquiv n (Braid.PositiveBraidMonoid.σ i) = Canon.PositiveBraidMonoid.σ i :=
  rfl

/-- The elements represented by a positive word correspond. -/
theorem monoidEquiv_mk (w : FreeMonoid (Fin (n - 1))) :
    monoidEquiv n (Braid.PositiveBraidMonoid.mk n w) =
      PresentedMonoid.mk (Canon.PositiveBraidRel n) w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul a w ih =>
    rw [map_mul, map_mul, map_mul, ih]
    rfl

/-- The isomorphism takes the element that the complement word of two generators represents to the
complement of the one for the other. -/
theorem monoidEquiv_mk_word (a b : Fin (n - 1)) :
    monoidEquiv n (Braid.PositiveBraidMonoid.mk n
      ((artinComplement (CoxeterMatrix.A (n - 1))).word a b)) =
        Canon.PositiveBraidMonoid.compl a b := by
  rw [monoidEquiv_mk, ← complement_eq]
  rfl

/-- The isomorphism keeps the length. -/
theorem length_monoidEquiv (x : Braid.PositiveBraidMonoid n) :
    Canon.PositiveBraidMonoid.length (monoidEquiv n x) = PositiveBraid.length n x := by
  have h : (Canon.PositiveBraidMonoid.length (n := n)).comp (monoidEquiv n).toMonoidHom =
      PositiveBraid.length n :=
    Braid.PositiveBraidMonoid.hom_ext fun _ => rfl
  exact DFunLike.congr_fun h x

/-- The isomorphism takes the reversal to the reversal. -/
theorem rev_monoidEquiv (x : Braid.PositiveBraidMonoid n) :
    Canon.PositiveBraidMonoid.rev (monoidEquiv n x) =
      monoidEquiv n (Published.Braid.positiveReversal n x).unop := by
  induction x using Submonoid.induction_of_closure_eq_top_left
    (Braid.PositiveBraidMonoid.closure_range_σ n) with
  | one => rfl
  | mul_left x hx y ih =>
    obtain ⟨a, rfl⟩ := hx
    rw [map_mul, Canon.PositiveBraidMonoid.rev_mul, ih, map_mul, MulOpposite.unop_mul, map_mul]
    rfl

/-- The product of the first `k` generators, for `k` at most the number of generators. -/
theorem row_eq {k : ℕ} (hk : k ≤ n - 1) :
    Canon.PositiveBraidMonoid.row n k =
      (((List.finRange (n - 1)).take k).map Canon.PositiveBraidMonoid.σ).prod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Canon.PositiveBraidMonoid.row, ih (by omega), Canon.PositiveBraidMonoid.gen_of_lt hk,
      List.take_add_one, List.map_append, List.prod_append]
    simp [show k < n - 1 from hk]

/-- The isomorphism takes the ascending run of the first `k` generators to the product of the first
`k` generators. There are `n - 1` generators; for greater `k` the product is that of all of them. -/
theorem monoidEquiv_ascendingRun (k : ℕ) (hn : 0 < n) :
    monoidEquiv n (PositiveBraid.ascendingRun ⟨min k (n - 1), by omega⟩) =
      Canon.PositiveBraidMonoid.row n k := by
  have h : Canon.PositiveBraidMonoid.row n k =
      Canon.PositiveBraidMonoid.row n (min k (n - 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases Nat.lt_or_ge k (n - 1) with hk | hk
      · rw [min_eq_left (by omega : k + 1 ≤ n - 1)]
      · rw [min_eq_right hk] at ih
        rw [min_eq_right (by omega : n - 1 ≤ k + 1), Canon.PositiveBraidMonoid.row, ih,
          Canon.PositiveBraidMonoid.gen, dif_neg (by omega), mul_one]
  rw [h, row_eq (min_le_right _ _), PositiveBraid.ascendingRun, map_list_prod, List.map_map]
  rfl

end Published3.Links.PositiveMonoid
