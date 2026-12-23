import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Published2.HeegaardStabilisation

/-!
# Stabilisations of a Heegaard diagram at a point

A stabilisation of a Heegaard diagram at a point is a connected sum with a torus there.  The proofs
on Floer homology separate the map that forms the sum from the condition that it carries the marked
points to the marked points; officially this condition is part of the map.

## Main results

* `Published2.Links.HeegaardStabilisation.isSumMap_iff`: the maps.
* `Published2.Links.HeegaardStabilisation.isStabilisationAt_iff`: the diagrams.
-/

open Set

namespace Published2.Links.HeegaardStabilisation

open FloerAnalysis Published2.HeegaardStabilisation

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface} {p : D.Surface}

/-- A partial diffeomorphism exhibits a diagram as the connected sum with a torus in the official
sense exactly when it does so in the sense of the proofs, which disregards marked points of the new
diagram, and carries the basepoints to the basepoints and the further points, of which the point of
the sum is none, to the further points. -/
theorem isSumMap_iff {f : OpenPartialHomeomorph D.Surface D'.Surface} :
    IsSumMap D z D' z' p f ↔
      PointedDiagram.IsStabilisationMap D D' p f ∧ p ∉ z ∧ f '' range D.w = range D'.w ∧
        f '' z = z' := by
  constructor
  · rintro ⟨hp, hs, hz, hw, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩
    exact ⟨⟨a, b, c, fun h => hp (Or.inl h), hc, hs, ht, hf, hf', ho, hl, hu⟩,
      fun h => hp (Or.inr h), hw, hz⟩
  · rintro ⟨⟨a, b, c, hp, hc, hs, ht, hf, hf', ho, hl, hu⟩, hpz, hw, hz⟩
    exact ⟨fun h => h.elim hp hpz, hs, hz, hw, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩

/-- The stabilisations of a Heegaard diagram at a point are the official ones, for all diagrams, all
points and all further points. -/
theorem isStabilisationAt_iff :
    PointedDiagram.IsStabilisationAt D z D' z' p ↔ IsStabilisationAt D z D' z' p :=
  (PointedDiagram.isStabilisationAt_iff D z D' z').trans (exists_congr fun _ => isSumMap_iff.symm)

end Published2.Links.HeegaardStabilisation
