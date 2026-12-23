import Canon.Lemmas.CassonGordon.Twisted.FiniteCover
import Canon.Published3.Covering.Transfer

/-!
# The transfer of the cover of a cocycle

The cover of a cocycle with values in a finite group `G` has one lift of a singular simplex for each
element of `G`. The sum of these lifts is the official transfer.

## Main result

* `Published3.Links.CocycleTransfer.liftChain_eq`: the two maps of singular chains agree.
-/

open AlgebraicTopology Knot.CassonGordon Simplicial

namespace Published3.Links.CocycleTransfer

variable {X E G : Type} [TopologicalSpace X] [TopologicalSpace E] [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G} {n : ℕ}

/-- The lifts of a simplex are the ones with the values in the group. -/
theorem simplexLifts_eq_range (hp : IsCocycleCover a p b)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    simplexLifts p σ = Set.range (hp.liftSimplex σ) := by
  ext τ
  refine ⟨fun h => ⟨_, ((hp.lift n σ _).choose_spec.2 τ ⟨h, rfl⟩).symm⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact (hp.liftSimplex_spec σ g).1

/-- **The transfer.** The sum of the lifts of a singular chain to the cover of a cocycle with values
in a finite group is the official transfer of the covering map. -/
theorem liftChain_eq [Fintype G] (hp : IsCocycleCover a p b) (n : ℕ) :
    hp.liftChain n = chainTransfer p n := by
  refine congrArg (Finsupp.linearCombination ℤ) (funext fun σ => ?_)
  have hinj : Function.Injective (hp.liftSimplex σ) := fun g g' h => by
    rw [← (hp.liftSimplex_spec σ g).2, h, (hp.liftSimplex_spec σ g').2]
  rw [simplexLifts_eq_range hp, finsum_mem_range hinj, finsum_eq_sum_of_fintype]

end Published3.Links.CocycleTransfer
