import Canon.Lemmas.Graph.SpinNetwork
import Canon.Published3.PottsModel.EdgeFactor

/-!
# The factors of the edges of a spin network are those of the Potts model

## Main results

* `Published3.Links.edgeFactor_eq_pottsModel`
-/

namespace Published3.Links

/-- The factor of an edge of a spin network is that of the Potts model with the two spins as
colours, for the weight of the class of the edge. -/
theorem edgeFactor_eq_pottsModel {K : Type*} [Field K] (σ : ℕ → Bool) (e : ℕ × ℕ × ℕ) :
    Graph.SpinNetwork.edgeFactor σ e =
      PottsModel.edgeFactor (Graph.SpinNetwork.weight K e.2.2) (σ e.1) (σ e.2.1) :=
  congrArg (1 + ·) (mul_boole _ _).symm

end Published3.Links
