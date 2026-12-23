import Canon.Lemmas.Grid.UnitQuotient
import Canon.Published3.Grid.TModifiedGrading

/-!
# The weight of a monomial is minus half its `t`-modified grading

The proofs on the concordance invariants of grid homology set some of the variables `U_i` equal to
one and keep a weight of the monomials that remain.  In the `t`-modified complex each variable `U_i`
is the power `v ^ (2 - t)`, and the weight is `-1/2` times the `t`-modified grading.

## Main results

* `Published3.Links.UnitWeight.unitWeight_eq_tModifiedGrading`
-/

namespace Published3.Links.UnitWeight

/-- **The weight of a monomial** in the variables `U_i` at a grid state is minus half of the
`t`-modified grading of the state times the power of `v` which that monomial is, each `U_i` being
`v ^ (2 - t)`. -/
theorem unitWeight_eq_tModifiedGrading {n : ℕ} (G : Grid.Diagram n) (t : ℝ) {Z : Finset (Fin n)}
    (x : Equiv.Perm (Fin n)) (a : {i : Fin n // i ∉ Z} →₀ ℕ) :
    G.unitWeight t x a =
      -(1 / 2) * Published3.Grid.tModifiedGrading G t x ((2 - t) * ∑ i, (a i : ℝ)) := by
  rw [Grid.Diagram.unitWeight, Published3.Grid.tModifiedGrading, ← G.totalAlexander_cast x,
    Rat.cast_intCast]
  ring

end Published3.Links.UnitWeight
