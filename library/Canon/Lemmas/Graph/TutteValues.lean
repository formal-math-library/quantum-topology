import Canon.Graph.Tutte
import Canon.Lemmas.Graph.RankValues
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# First values of the Tutte polynomial

The Tutte polynomial written out as a finite sum, its value `0` on infinite graphs, and its values
on the graphs with at most two vertices: `1` on a finite edgeless graph, `y ^ k` on one vertex
with `k` loops, and `x + y + ⋯ + y ^ (k - 1)` on two vertices joined by `k ≥ 1` parallel edges.
Its evaluations at `(2, 2)`, `(1, 1)`, `(2, 1)` and `(1, 2)` count all sets of edges, the spanning
forests of full rank, the spanning forests, and the sets of edges of full rank.
-/

namespace Graph

variable {α β : Type*}

open MvPolynomial

/-- The Tutte polynomial of a finite multigraph as a sum over the finite sets of edges. -/
theorem tuttePolynomial_eq_sum {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    G.tuttePolynomialB = ∑ A ∈ hE.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (A : Set β)) *
        (X 1 - 1) ^ G.nullity (A : Set β) := by
  unfold tuttePolynomialB
  rw [dif_pos ⟨hV, hE⟩]

/-- The Tutte polynomial of a finite multigraph as a sum over the finite subsets of any finite set
`S` that is known to be its edge set. -/
theorem tuttePolynomial_eq_sum_of_edgeSet_eq {G : Graph α β} (hV : V(G).Finite) {S : Set β}
    (hES : E(G) = S) (hS : S.Finite) :
    G.tuttePolynomialB = ∑ A ∈ hS.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank S - G.rank (A : Set β)) *
        (X 1 - 1) ^ G.nullity (A : Set β) := by
  subst hES
  exact tuttePolynomial_eq_sum hV hS

/-- A multigraph with infinitely many vertices has Tutte polynomial zero, by convention. -/
theorem tuttePolynomial_of_infinite_vertexSet {G : Graph α β} (hV : V(G).Infinite) :
    G.tuttePolynomialB = 0 := by
  unfold tuttePolynomialB
  rw [dif_neg (fun h => hV h.1)]

/-- A multigraph with infinitely many edges has Tutte polynomial zero, by convention. -/
theorem tuttePolynomial_of_infinite_edgeSet {G : Graph α β} (hE : E(G).Infinite) :
    G.tuttePolynomialB = 0 := by
  unfold tuttePolynomialB
  rw [dif_neg (fun h => hE h.2)]

/-- The Tutte polynomial of a finite edgeless graph is `1`. -/
theorem tuttePolynomial_noEdge {V : Set α} (hV : V.Finite) (β : Type*) :
    (noEdge V β).tuttePolynomialB = 1 := by
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq (G := noEdge V β) (S := ∅) hV rfl Set.finite_empty]
  simp [rank_noEdge_eq_zero, nullity_noEdge_eq_zero]

/-- The sum of `(y - 1) ^ |A|` over the subsets `A` of a finite set `S` is `y ^ |S|`. -/
theorem sum_powerset_sub_one_pow_card {R : Type*} [CommRing R] (y : R) (S : Finset β) :
    ∑ A ∈ S.powerset, (y - 1) ^ A.card = y ^ S.card := by
  have h := Finset.sum_pow_mul_eq_add_pow (y - 1) 1 S
  simpa using h

/-- The sum over the subsets `A` of a finite set `S` of `x - 1` for the empty set and of
`(y - 1) ^ (|A| - 1)` for the others is `x - 1 + (1 + y + ⋯ + y ^ (|S| - 1))`. -/
theorem sum_powerset_ite_card_eq_zero {R : Type*} [CommRing R] (x y : R) (S : Finset β) :
    ∑ A ∈ S.powerset, (if A.card = 0 then x - 1 else (y - 1) ^ (A.card - 1)) =
      x - 1 + ∑ i ∈ Finset.range S.card, y ^ i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, ih, Finset.card_insert_of_notMem ha,
      Finset.sum_range_succ, ← sum_powerset_sub_one_pow_card y S, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun A hA => ?_
    have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
    rw [Finset.card_insert_of_notMem haA, if_neg (Nat.succ_ne_zero _)]
    rfl

/-- The Tutte polynomial of one vertex with `k` loops is `y ^ k`. -/
theorem tuttePolynomial_bouquet (v : α) {S : Set β} (hS : S.Finite) :
    (bouquet v S).tuttePolynomialB = X 1 ^ S.ncard := by
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq (G := bouquet v S) (S := S) (by simp) rfl hS]
  have h : ∀ A ∈ hS.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ ((bouquet v S).rank S -
        (bouquet v S).rank (A : Set β)) * (X 1 - 1) ^ (bouquet v S).nullity (A : Set β) =
      (X 1 - 1) ^ A.card := by
    intro A hA
    have hAS : (A : Set β) ⊆ S := by
      intro a ha
      have := Finset.mem_powerset.mp hA ha
      simpa using this
    rw [rank_bouquet_eq_zero, rank_bouquet_eq_zero, nullity_bouquet_eq_ncard,
      Set.inter_eq_self_of_subset_right hAS, Set.ncard_coe_finset]
    simp
  rw [Finset.sum_congr rfl h, sum_powerset_sub_one_pow_card, Set.ncard_eq_toFinset_card S hS]

/-- The Tutte polynomial of two distinct vertices joined by `k ≥ 1` parallel edges is
`x + y + ⋯ + y ^ (k - 1)`, written here as `x - 1 + (1 + y + ⋯ + y ^ (k - 1))`. -/
theorem tuttePolynomial_banana {u v : α} (huv : u ≠ v) {S : Set β} (hS : S.Finite)
    (hne : S.Nonempty) :
    (banana u v S).tuttePolynomialB = X 0 - 1 + ∑ i ∈ Finset.range S.ncard, X 1 ^ i := by
  rw [tuttePolynomial_eq_sum_of_edgeSet_eq (G := banana u v S) (S := S) (by simp) rfl hS]
  have h : ∀ A ∈ hS.toFinset.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ ((banana u v S).rank S -
        (banana u v S).rank (A : Set β)) * (X 1 - 1) ^ (banana u v S).nullity (A : Set β) =
      if A.card = 0 then X 0 - 1 else (X 1 - 1) ^ (A.card - 1) := by
    intro A hA
    have hAS : (A : Set β) ⊆ S := by
      intro a ha
      have := Finset.mem_powerset.mp hA ha
      simpa using this
    rw [rank_banana_eq_one huv (by rwa [Set.inter_self])]
    by_cases hA0 : A = ∅
    · subst hA0
      simp [rank_empty_eq_zero, nullity_empty_eq_zero]
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      have hSA : (S ∩ (A : Set β)).Nonempty := ⟨e, hAS he, he⟩
      rw [if_neg (fun h0 => hA0 (Finset.card_eq_zero.mp h0)), rank_banana_eq_one huv hSA,
        nullity_banana_eq_ncard_sub_one huv hSA, Set.inter_eq_self_of_subset_right hAS,
        Set.ncard_coe_finset]
      simp
  rw [Finset.sum_congr rfl h, sum_powerset_ite_card_eq_zero, Set.ncard_eq_toFinset_card S hS]

/-! ### Evaluations -/

/-- At `x = y = 2` the Tutte polynomial of a finite multigraph is the number of sets of edges,
`2 ^ |E|`. -/
theorem eval_two_two_tuttePolynomial {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 2] G.tuttePolynomialB = 2 ^ E(G).ncard := by
  rw [tuttePolynomial_eq_sum hV hE, map_sum]
  have h : ∀ A ∈ hE.toFinset.powerset, MvPolynomial.eval ![2, 2]
      ((X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (A : Set β)) *
        (X 1 - 1) ^ G.nullity (A : Set β)) = 1 := by
    intro A _
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powerset,
    Set.ncard_eq_toFinset_card _ hE]
  simp

open Classical in
/-- At `x = y = 1` the Tutte polynomial of a finite multigraph is the number of sets of edges of
nullity zero whose rank is at least the rank of the whole edge set: the spanning forests with as
many components as the graph, which are the spanning trees when the graph is connected. -/
theorem eval_one_one_tuttePolynomial {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![1, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        G.rank E(G) ≤ G.rank (A : Set β) ∧ G.nullity (A : Set β) = 0).card : ℤ) := by
  rw [tuttePolynomial_eq_sum hV hE, map_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h1 : G.rank E(G) ≤ G.rank (A : Set β) <;> by_cases h2 : G.nullity (A : Set β) = 0
  · simp [h1, h2, Nat.sub_eq_zero_of_le h1]
  · simp [h1, h2]
  · have h3 : G.rank E(G) - G.rank (A : Set β) ≠ 0 := by omega
    simp [h1, h2, h3]
  · simp [h1, h2]

open Classical in
/-- At `x = 2`, `y = 1` the Tutte polynomial of a finite multigraph is the number of sets of edges
of nullity zero: the spanning forests. -/
theorem eval_two_one_tuttePolynomial {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![2, 1] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β => G.nullity (A : Set β) = 0).card : ℤ) := by
  rw [tuttePolynomial_eq_sum hV hE, map_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h2 : G.nullity (A : Set β) = 0
  · simp [h2]
  · simp [h2]

open Classical in
/-- At `x = 1`, `y = 2` the Tutte polynomial of a finite multigraph is the number of sets of edges
whose rank is at least the rank of the whole edge set: the spanning subgraphs with as many
components as the graph, which are the connected spanning subgraphs when the graph is
connected. -/
theorem eval_one_two_tuttePolynomial {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) :
    MvPolynomial.eval ![1, 2] G.tuttePolynomialB =
      ((hE.toFinset.powerset.filter fun A : Finset β =>
        G.rank E(G) ≤ G.rank (A : Set β)).card : ℤ) := by
  rw [tuttePolynomial_eq_sum hV hE, map_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h1 : G.rank E(G) ≤ G.rank (A : Set β)
  · simp [h1, Nat.sub_eq_zero_of_le h1]
  · have h3 : G.rank E(G) - G.rank (A : Set β) ≠ 0 := by omega
    simp [h1, h3]

end Graph
