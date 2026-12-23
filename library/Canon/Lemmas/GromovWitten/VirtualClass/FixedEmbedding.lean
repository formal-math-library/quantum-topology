/-
The space of fixed maps lies in the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FixedOrbifold
import Canon.Lemmas.GromovWitten.VirtualClass.GluingContinuity
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff

/-!
# The space of fixed maps as a subspace

The space of the fixed maps is glued from the moduli spaces of the curves at the vertices of the
numbered graphs.  Its topology is that of a closed subspace of the space of stable maps.

## Main results

* `GromovWitten.FixedMaps.FixedSpace.isClosedEmbedding`
-/

open Topology

namespace GromovWitten.FixedMaps

/-- **The fixed maps are a closed subspace of the space of stable maps.** -/
theorem FixedSpace.isClosedEmbedding {g h n d : ℕ} (hd : 0 < d) :
    IsClosedEmbedding fun x : FixedSpace g h n d => (x.1 : StableMap.Moduli g (h + n) d) := by
  have := StableMap.t2Space_stableMaps (g := g) (n := h + n) hd
  refine Continuous.isClosedEmbedding (continuous_def.2 fun U hU => isOpen_fixedSpace_iff.2 fun Γ =>
    ?_) fun x y hxy => Subtype.ext (Subtype.ext hxy)
  exact hU.preimage (continuous_glueMap Γ.exists_slot)

end GromovWitten.FixedMaps
