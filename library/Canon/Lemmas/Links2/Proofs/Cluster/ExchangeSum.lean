/-
The exchange polynomials of a seed with principal coefficients.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Adjacent

/-!
# Exchange polynomials

The exchange polynomial of a mutation of a seed with principal coefficients is the product of the
cluster variable that the mutation changes and the official new one.

## Main results

* `Published2.Links.Cluster.prinExchangeSum_eq`: the exchange relation.
-/

namespace Published2.Links.Cluster

/-- **The exchange relation with principal coefficients**: for every integer matrix `η` and every
mutable index `k`, and for coordinates `z` with `A k ≠ 0`, the exchange polynomial is the product of
`A k` and of the coordinate `A k` of the seed after the official mutation at `k`. -/
theorem prinExchangeSum_eq {J F : Type*} [DecidableEq J] [Fintype J] [Field F] (η : Matrix J J ℤ)
    (k : J) {z : J ⊕ J → F} (hz : z (.inl k) ≠ 0) :
    GarsideBaxter.DonaldsonThomas.prinExchangeSum η k z =
      z (.inl k) * _root_.Cluster.principalARun η [k] z (.inl k) := by
  simp [_root_.Cluster.principalARun, _root_.Cluster.principalAMutation, hz]

end Published2.Links.Cluster
