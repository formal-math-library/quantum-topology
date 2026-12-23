import Canon.Published2.NormalGaussMap
import Canon.TangleGeneral.Continuous.Proofs.Descent
import Canon.TangleGeneral.Higher.Proofs.NormalPlanes

/-!
# The normal planes of a family are the values of normal Gauss maps

A simplex of embedded bordisms in the times alone is a family of submanifolds of a Euclidean space.
The map `TangleGeneral.Higher.normalPlanes` gives the normal plane at each point of each member. For
all families it is, on each member, the normal Gauss map `Published2.NormalGaussMap.gaussMap` of
this submanifold.
-/

open HigherBord HigherTangle
open TangleGeneral.Continuous TangleGeneral.Higher TangleGeneral.Labels

open Published2.NormalGaussMap

namespace Published2.Links.NormalGaussMap

variable {k n l : ℕ} {K : Fin (k + n) → ℕ}

/-- The normal planes of a family of submanifolds of a Euclidean space are on each member those of
its normal Gauss map. -/
theorem normalPlanes_eq_gaussMap (σ : PBordSimplex 0 n (k + n) K l) (s : ExtSimplex l)
    (x : fibre σ.M s) : normalPlanes σ ⟨(x, s), x.2⟩ =
      gaussMap (StableFraming.self _) (fun _ => exists_isLocalEquationAt_fibre σ) x := by
  have h := (toSubmodule_normalPlanes σ ⟨(x, s), x.2⟩).trans (Submodule.range_starProjection _).symm
  exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlanes σ _).2.1
    isStarProjection_starProjection).2 h)

end Published2.Links.NormalGaussMap
