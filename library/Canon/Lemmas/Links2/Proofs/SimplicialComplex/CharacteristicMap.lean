import Canon.Lemmas.Links2.Proofs.OrderedSimplex.SingularManifold
import Canon.Lemmas.Links2.Proofs.SimplicialComplex.Realization

/-!
# Ordered simplices as maps to the realisation

An ordered simplex of a finite complex is a map from the standard simplex to the realisation. The
homeomorphism of the two realisations takes the official map to that of the proofs.

## Main result

* `Published2.Links.SimplicialComplex.realizationHomeomorph_characteristicMap`
-/

namespace Published2.Links.SimplicialComplex

open SharedLemmasB (orderedComplexEquiv)
open Published2.Links.OrderedSimplex (orderedSimplexEquiv)

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}

/-- **Simplices of the realisation.** For every ordered simplex of a finite complex the two maps
from the standard simplex to the realisation correspond. -/
theorem realizationHomeomorph_characteristicMap {K : Canon.OrderedSimplicialComplex V}
    (σ : (orderedComplexEquiv.symm K).1.OrderedSimplex n) (s : stdSimplex ℝ (Fin (n + 1))) :
    realizationHomeomorph K.toAbstractSimplicialComplex
        (SimplicialRealization.characteristicMap σ s) =
      (orderedSimplexEquiv σ).toRealization s := by
  refine Subtype.ext (funext fun v => ?_)
  refine (Finsupp.sum_apply ..).trans ((Finsupp.sum_fintype _ _ fun _ => ?_).trans ?_)
  · rw [Finsupp.single_zero, Finsupp.zero_apply]
  · refine Eq.trans ?_ (FunOnFinite.linearMap_apply_apply ℝ ℝ σ.1 s.1 v).symm
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

end Published2.Links.SimplicialComplex
