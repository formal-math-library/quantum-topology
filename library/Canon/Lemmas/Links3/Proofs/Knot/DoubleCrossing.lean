import Canon.Lemmas.Links3.Proofs.Knot.ClaspTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant

/-!
# Two arches that cross twice

`Canon.BeadCalculus.Examples.doubleCrossing` draws two arches that cross twice, with any of the
strands on top at each crossing.  With the strand from the lower left on top at both crossings it is
the clasp `BottomTangleDiagram.cPlus`, and no other choice gives a diagram isotopic to the clasp.
-/

open Canon.SlicedTangle

namespace Published3.Links

/-- **Two arches that cross twice** are isotopic to the official clasp exactly when the strand from
the lower left is on top at both crossings. -/
theorem doubleCrossing_equivalent_cPlus_iff {o o' : Bool} :
    (Canon.BeadCalculus.Examples.doubleCrossing o o').diagram.Equivalent
      isBottomTangle_cPlus.sliced ↔ o = true ∧ o' = true := by
  constructor
  · intro h
    have h := WordIsotopic.selfWrithe_eq () ⟨_, _, h.trans _ _ _ (clasp_equivalent_cPlus.symm _ _)⟩
    cases o <;> cases o' <;>
      simp [selfWrithe, selfWeight, Slice.selfFactor, crossingIsPositive, colourWeight] at h ⊢
  · rintro ⟨rfl, rfl⟩
    exact clasp_equivalent_cPlus

end Published3.Links
