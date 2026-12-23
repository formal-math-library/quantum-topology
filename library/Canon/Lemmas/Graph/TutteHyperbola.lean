import Canon.Lemmas.Graph.RankDeletionContraction
import Canon.Lemmas.Graph.TutteValues

/-!
# The Tutte polynomial on the hyperbola `(x - 1) (y - 1) = 1`

At a point `(a, b)` of a commutative ring with `(a - 1) * (b - 1) = 1`, every term of the
rank-nullity sum of a finite multigraph is `(a - 1) ^ r(E) * (b - 1) ^ |A|`, and the sum over all
sets `A` of edges is `(a - 1) ^ r(E) * b ^ |E|`: on this hyperbola the value of the Tutte
polynomial is read off from the rank and the number of edges.
-/

namespace Graph

variable {α β : Type*}

open MvPolynomial

/-- On the hyperbola `(x - 1) * (y - 1) = 1` the Tutte polynomial of a finite multigraph with
edge set `E` takes the value `(x - 1) ^ r(E) * y ^ |E|`. -/
theorem aeval_tuttePolynomial_of_hyperbola {R : Type*} [CommRing R] {G : Graph α β}
    (hV : V(G).Finite) (hE : E(G).Finite) {a b : R} (h : (a - 1) * (b - 1) = 1) :
    aeval ![a, b] G.tuttePolynomialB = (a - 1) ^ G.rank E(G) * b ^ E(G).ncard := by
  rw [tuttePolynomial_eq_sum hV hE, map_sum]
  have key : ∀ A ∈ hE.toFinset.powerset, aeval ![a, b]
      ((X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (G.rank E(G) - G.rank (A : Set β)) *
        (X 1 - 1) ^ G.nullity (A : Set β)) = (a - 1) ^ G.rank E(G) * (b - 1) ^ A.card := by
    intro A hA
    have hAE : (A : Set β) ⊆ E(G) := by
      intro e he
      exact (Set.Finite.mem_toFinset hE).1 (Finset.mem_powerset.1 hA he)
    have h1 : G.rank (A : Set β) ≤ G.rank E(G) := rank_le_rank_of_subset hV hAE
    have h2 : G.rank (A : Set β) ≤ A.card := by
      have h3 := rank_le_ncard_edgeSet_inter hV hE (A : Set β)
      rwa [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset] at h3
    have h4 : G.nullity (A : Set β) = A.card - G.rank (A : Set β) := by
      unfold nullity
      rw [Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]
    simp only [map_mul, map_pow, map_sub, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, h4]
    calc (a - 1) ^ (G.rank E(G) - G.rank (A : Set β)) * (b - 1) ^ (A.card - G.rank (A : Set β))
        = (a - 1) ^ (G.rank E(G) - G.rank (A : Set β)) *
            (b - 1) ^ (A.card - G.rank (A : Set β)) *
            ((a - 1) * (b - 1)) ^ G.rank (A : Set β) := by rw [h, one_pow, mul_one]
      _ = (a - 1) ^ (G.rank E(G) - G.rank (A : Set β) + G.rank (A : Set β)) *
            (b - 1) ^ (A.card - G.rank (A : Set β) + G.rank (A : Set β)) := by
          rw [mul_pow, pow_add, pow_add]
          ring
      _ = (a - 1) ^ G.rank E(G) * (b - 1) ^ A.card := by
          rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_powerset_sub_one_pow_card,
    Set.ncard_eq_toFinset_card _ hE]

end Graph
