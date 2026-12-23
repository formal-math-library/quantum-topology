import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Published3.Cluster.TropicalReflection

/-!
# Reflections at the vertices of sign one

For the truncated characters of a bipartite quiver the proofs use the piecewise-linear reflection
`Cluster.signedReflect` at the vertices of sign `1`.  It is the official involution
`Published3.Cluster.tropicalReflection` of this sign.

## Main result

* `Published3.Links.SignedReflection.signedReflect_eq_tropicalReflection`
-/

namespace Published3.Links.SignedReflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The reflection at the vertices of sign `1`.**  For a graph without loops, with `a k j` edges
between `k` and `j`, the reflection of the proofs is the official involution `τ₊` of every matrix
whose entries off the diagonal are `-a k j` in row `j` and column `k`. -/
theorem signedReflect_eq_tropicalReflection {a : ι → ι → ℕ} (ha : ∀ j, a j j = 0)
    {A : Matrix ι ι ℤ} (hA : ∀ j k, j ≠ k → A j k = -a k j) {ε : ι → ℤ} {e : ι → ℤˣ}
    (he : ∀ j, e j = 1 ↔ ε j = 1) (γ : ι → ℤ) :
    _root_.Cluster.signedReflect a ε γ = Cluster.tropicalReflection A e 1 γ := by
  funext j
  have h : ∑ k ∈ Finset.univ.erase j, A j k * max (γ k) 0 = -∑ k, (a k j : ℤ) * max (γ k) 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ha, Nat.cast_zero, zero_mul, zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => by rw [hA j k (Finset.ne_of_mem_erase hk).symm, neg_mul]
  rw [_root_.Cluster.signedReflect, Cluster.tropicalReflection, h]
  simp only [he, sub_neg_eq_add, neg_add_eq_sub]

end Published3.Links.SignedReflection
