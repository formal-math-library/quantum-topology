import Canon.Algebra.Central.DivisionRing.Trace
import Canon.Other.Proofs.Algebra.CenterSpectrum
import Canon.RingTheory.RankOverCenter

/-!
# The rank of a ring over its centre

Let `Z` be the centre of a ring `A` and `Q` the ring of fractions of `Z`. The rank of `A` over `Z`
is the dimension of `Q ⊗[Z] A` over `Q`. It is defined for a centre that is a domain by
`Ring.rankOverCenter`, and for every ring by `Canon.rankOverCenter` and by `Ring.rankOverCenterB`.
The three are the same cardinal.

## Main results

* `Published.Links.RankOverCenter.rankOverCenter_eq`: `Canon.rankOverCenter` is
  `Ring.rankOverCenter` where the centre is a domain.
* `Published.Links.RankOverCenter.rankOverCenter_eq_rankOverCenterB`: `Canon.rankOverCenter` is
  `Ring.rankOverCenterB` for every ring.
-/

namespace Published.Links.RankOverCenter

variable (A : Type*) [Ring A]

/-- **The two ranks over the centre agree**: for a ring whose centre is a domain,
`Canon.rankOverCenter` and `Ring.rankOverCenter` are the same cardinal, finite or infinite. -/
theorem rankOverCenter_eq [IsDomain (Subring.center A)] :
    Canon.rankOverCenter A = Ring.rankOverCenter A :=
  rfl

/-- For every ring, `Canon.rankOverCenter` is the cardinal `Ring.rankOverCenterB`, which uses the
total ring of fractions of the centre. -/
theorem rankOverCenter_eq_rankOverCenterB : Canon.rankOverCenter A = Ring.rankOverCenterB A :=
  rfl

end Published.Links.RankOverCenter
