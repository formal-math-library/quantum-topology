/-
The elements of a polynomial ring given by the exchange relations of a bipartite seed.
-/
import Canon.Lemmas.Cluster.Bipartite.PolynomialRing
import Canon.Published3.Cluster.FrozenPolynomial

/-!
# Exchange relations with sets of neighbours

`Cluster.frozenElement N k` is the polynomial `x_k x'_k - ∏ x_j`, the product over a set `N k` of
neighbours of `k`. If a matrix has the entry `-1` at these neighbours and `0` elsewhere off the
diagonal, as the Cartan matrix of a simply laced diagram has, this is the frozen variable
`Published3.Cluster.frozenPolynomial` of the matrix.

## Main results

* `Published3.Links.FrozenElement.frozenPolynomial_eq`: the two polynomials agree.
* `Published3.Links.FrozenElement.frozenPolynomial_neighbourMatrix`: every choice of sets of
  neighbours comes from a matrix.
-/

namespace Published3.Links.FrozenElement

open MvPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The polynomials agree** for a matrix whose entries off the diagonal are `-1` at the neighbours
and `0` elsewhere. -/
theorem frozenPolynomial_eq {N : I → Finset I} {A : Matrix I I ℤ} {k : I} (hk : k ∉ N k)
    (hA : ∀ j ≠ k, A k j = if j ∈ N k then -1 else 0) :
    Published3.Cluster.frozenPolynomial ℤ A k = Cluster.frozenElement N k := by
  have h : ∏ j ∈ Finset.univ.erase k, (X (.inl j) : MvPolynomial (I ⊕ I) ℤ) ^ (-A k j).toNat =
      ∏ j ∈ N k, X (.inl j) := by
    rw [← Finset.prod_subset (s₁ := N k)]
    · exact Finset.prod_congr rfl fun j hj => by
        rw [hA j fun e => hk (e ▸ hj), if_pos hj]
        exact pow_one _
    · exact fun j hj => Finset.mem_erase.2 ⟨fun e => hk (e ▸ hj), Finset.mem_univ j⟩
    · intro j hj hj'
      rw [hA j (Finset.ne_of_mem_erase hj), if_neg hj']
      exact pow_zero _
  rw [Published3.Cluster.frozenPolynomial, Cluster.frozenElement, h]

/-- The matrix with the entry `2` on the diagonal and `-1` at the neighbours gives the polynomials
of any sets of neighbours. -/
theorem frozenPolynomial_neighbourMatrix {N : I → Finset I} (hN : ∀ k, k ∉ N k) (k : I) :
    Published3.Cluster.frozenPolynomial ℤ
      (fun i j => if i = j then 2 else if j ∈ N i then -1 else 0) k = Cluster.frozenElement N k :=
  frozenPolynomial_eq (hN k) fun _ hj => if_neg hj.symm

end Published3.Links.FrozenElement
