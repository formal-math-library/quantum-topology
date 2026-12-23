/-
The fixed maps with boundary lie in the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.OpenIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.FixedEmbedding

/-!
# The space of fixed maps with boundary as a subspace

A stable map with boundary that the circle fixes varies with its closed part alone.  The topology of
the space of these maps is that of a closed subspace of the space of stable maps.

## Main results

* `GromovWitten.FixedMaps.isClosedEmbedding_closedPart`
-/

open Topology

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ} (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
  (hμ : ∀ j, 0 < μ j)

/-- **The fixed maps with boundary are a closed subspace of the space of stable maps**, which
contains their closed parts. -/
theorem isClosedEmbedding_closedPart (hd : 0 < d) :
    IsClosedEmbedding fun y : BorderedMap.fixedLocus P Q ε g n d μ =>
      ((closedPart ε hP hQ hPQ hμ (.inl hd) y).1 : StableMap.Moduli g (h + n) d) :=
  (FixedSpace.isClosedEmbedding hd).comp
    (joinFixedHomeomorph ε hP hQ hPQ hμ (.inl hd)).symm.isClosedEmbedding

end GromovWitten.FixedMaps
