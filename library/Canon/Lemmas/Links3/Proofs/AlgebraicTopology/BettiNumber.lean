import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Links.Proofs.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Port.Topology.SingularHomology.RationalBetti
import Canon.Lemmas.SingularHomology.Betti

/-!
# Betti numbers over a field and the official Betti numbers

Some proofs take the Betti number of a space over a field `k` to be the dimension of its singular
homology with coefficients in `k`. Over a field of characteristic zero this is the official Betti
number, the rank of the integral homology, and over no other field.

## Main results

* `Published3.Links.BettiNumber.bettiNumber_eq`: the two notions agree in characteristic zero.
* `Published3.Links.BettiNumber.forall_bettiNumber_eq_iff`: they agree for all spaces exactly when
  the field has characteristic zero.
-/

noncomputable section

namespace Published3.Links.BettiNumber

/-- Over `ℚ` the dimension of the `n`-th singular homology of a space is its official `n`-th Betti
number, all infinite values being read as `⊤`. -/
theorem bettiNumber_rat (n : ℕ) (X : Type) [TopologicalSpace X] :
    Port.bettiNumber ℚ n X = Cardinal.toENat (AlgebraicTopology.bettiNumber n X) := by
  rw [Port.bettiNumber_rat_eq_rank]
  exact congrArg _ (AlgebraicTopology.bettiNumber_eq_rank_of_linearEquiv
    (AlgebraicTopology.otherHomologyEquiv n X)).symm

variable (k : Type) [Field k]

/-- **Betti numbers.** Over a field of characteristic zero the dimension of the `n`-th singular
homology of a space is its official `n`-th Betti number, all infinite values being read as `⊤`. -/
theorem bettiNumber_eq [CharZero k] (n : ℕ) (X : Type) [TopologicalSpace X] :
    Port.bettiNumber k n X = Cardinal.toENat (AlgebraicTopology.bettiNumber n X) :=
  (Published.Links.BettiNumber.bettiNumber_eq_bettiNumber_rat k n X).trans (bettiNumber_rat n X)

/-- **The two Betti numbers agree for all spaces exactly in characteristic zero.** In characteristic
`p` they differ for a lens space with fundamental group of order `p`. -/
theorem forall_bettiNumber_eq_iff :
    (∀ (n : ℕ) (X : Type) [TopologicalSpace X],
      Port.bettiNumber k n X = Cardinal.toENat (AlgebraicTopology.bettiNumber n X)) ↔
      CharZero k := by
  refine ⟨fun h => ?_, fun _ n X _ => bettiNumber_eq k n X⟩
  refine (Published.Links.BettiNumber.forall_toNat_bettiNumber_eq_iff k).1 fun n X _ => ?_
  rw [← Published.Links.BettiNumber.toNat_bettiNumber ℚ n X]
  exact congrArg ENat.toNat ((h n X).trans (bettiNumber_rat n X).symm)

end Published3.Links.BettiNumber

end
