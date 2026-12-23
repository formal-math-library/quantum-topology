import Canon.Cluster.DonaldsonThomas
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TropicalExchange

/-!
# The tropical exchange of a mutation

The proofs move the points of a quantum seed under a mutation at `i` by a piecewise linear map that
is written with positive and negative parts. It is the official tropical cluster Poisson mutation.

## Main statements

* `Published2.Links.Cluster.tropicalExchange_eq_tropicalXMutation`
-/

namespace Published2.Links.Cluster

open _root_.Cluster

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The tropical exchange of the proofs at the exchangeable index `i` of a quantum seed is the
official tropical mutation at `i`, for every point and every square matrix with the column at `i` of
the exchange matrix of the seed; the other columns do not matter. -/
theorem tropicalExchange_eq_tropicalXMutation (S : Canon.QuantumSeed v F ex) (i : ex)
    {ε : Matrix ι ι ℤ} (hε : ∀ j, ε j i = S.B j i) (x : ι → ℤ) :
    S.tropicalExchange i x = tropicalXMutation ε i x := by
  ext j
  rw [Canon.QuantumSeed.tropicalExchange, tropicalXMutation, hε]
  refine if_congr Iff.rfl rfl ?_
  rcases lt_trichotomy (S.B j i) 0 with h | h | h
  · rw [max_eq_right h.le, max_eq_left (neg_pos.2 h).le, Int.sign_eq_neg_one_of_neg h, min_comm]
    ring_nf
  · simp [h]
  · rw [max_eq_left h.le, max_eq_right (neg_neg_of_pos h).le, Int.sign_eq_one_of_pos h, neg_one_mul,
      show min (0 : ℤ) (-x i) = -max (x i) 0 by omega]
    ring_nf

end Published2.Links.Cluster
