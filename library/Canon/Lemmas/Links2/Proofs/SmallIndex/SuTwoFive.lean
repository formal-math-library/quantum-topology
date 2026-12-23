/-
The graph of the even part of `SU(2)` at level five and the official Verlinde ring.
-/
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.TruncatedRule
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFiveSquare

/-!
# The even part of `SU(2)` at level five

The graph `SmallIndexSubfactors.suTwoFiveAdj` describes the multiplication by `V 2` on the span of
`V 0`, `V 2` and `V 4` in the Verlinde ring of `sl₂` at level five.

## Main result

* `Published2.Links.SuTwoFive.repr_basis_mul`: the edges are the structure constants.
-/

namespace Published2.Links.SuTwoFive

open Module SmallIndexSubfactors

/-- **The edges of the graph.**  Let the three even vertices stand for `V 0`, `V 2` and `V 4` and
the three odd ones for `V 2`, `V 0` and `V 4` in the Verlinde ring at level five.  Then an even and
an odd vertex are joined exactly when the second element occurs in the product of `V 2` and the
first one. -/
theorem repr_basis_mul {A : Type*} [Ring A] {V : Basis (Fin (5 + 1)) ℤ A}
    {dual : Fin (5 + 1) → Fin (5 + 1)} (h : IsSl2VerlindeRing 5 V dual) (x y : Fin 3) :
    V.repr (V 2 * V (![0, 2, 4] x)) (![2, 0, 4] y) = (suTwoFiveAdj x y).toNat := by
  rw [((TemperleyLieb.isSl2VerlindeRing_iff_truncatedCG V dual).1 h).2.2]
  revert x y
  decide

end Published2.Links.SuTwoFive
