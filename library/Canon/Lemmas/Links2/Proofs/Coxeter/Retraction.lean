import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Retraction
import Canon.Lemmas.Links2.Proofs.Coxeter.RightAngled
import Canon.Published2.RightAngledCoxeter.Retraction

/-!
# Retractions of right-angled Coxeter groups in two versions

Both versions kill the generators outside a set of vertices, as an endomorphism of the Coxeter group
of a graph.

## Main results

* `Published2.Links.RightAngledCoxeter.coxeterRetraction_eq`: the retractions agree.
-/

namespace Published2.Links.RightAngledCoxeter

/-- **The retractions agree** for every graph and every set of vertices. -/
theorem coxeterRetraction_eq {V : Type*} (G : SimpleGraph V) (U : Set V) :
    G.coxeterRetraction U = Published2.RightAngledCoxeter.retraction G U := by
  refine G.coxeterMatrix.toCoxeterSystem.ext_simple fun v => ?_
  refine Eq.trans ?_ (CoxeterSystem.lift_apply_simple _ _ v).symm
  by_cases hv : v ∈ U
  · rw [G.coxeterRetraction_simple_of_mem hv, if_pos hv]
    rfl
  · rw [G.coxeterRetraction_simple_of_notMem hv, if_neg hv]
    rfl

end Published2.Links.RightAngledCoxeter
