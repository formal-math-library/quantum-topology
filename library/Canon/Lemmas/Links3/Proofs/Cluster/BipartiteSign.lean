import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Published3.Cluster.SignFunction

/-!
# The signs of a bipartition

Some proofs give the exchangeable labels of a bipartite matrix signs, `-1` on the part `I₀` and `1`
on the other part. They are the values of the official sign function of the bipartition whose
positive part is the complement of `I₀`.
-/

namespace Published3.Links

/-- The sign of an exchangeable label is the official sign of its vertex. -/
theorem coe_signFunction_mutableVertex {n : ℕ} (I₀ : Finset (Fin n))
    [DecidablePred (· ∈ (I₀ : Set (Fin n))ᶜ)] (k : _root_.Cluster.mutableLabels n) :
    (Cluster.signFunction (I₀ : Set (Fin n))ᶜ (_root_.Cluster.mutableVertex k) : ℤ) =
      _root_.Cluster.bipartiteSign I₀ k := by
  by_cases h : _root_.Cluster.mutableVertex k ∈ I₀ <;>
    simp [Cluster.signFunction, _root_.Cluster.bipartiteSign, h]

end Published3.Links
