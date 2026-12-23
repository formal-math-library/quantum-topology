import Canon.Diagram.MoveBound.Proofs.Tower.PieceFrame
import Canon.Lemmas.Links2.LorentzModel
import Canon.Published2.KleinModel

/-!
# Hyperbolic 3-space as a slice of the future cone

The proofs use the homeomorphism `LowDimensionalTopology.Tower.sliceHomeomorph` from the upper half-space to
the vectors of time one in the future cone of Minkowski space.  This slice is the official
projective model of hyperbolic 3-space, and the homeomorphism is the official passage to it.

## Main results

* `coneSlice_eq`: the slice is the projective model.
* `coe_sliceHomeomorph`: the homeomorphism is the official map.
-/

open LowDimensionalTopology.Tower Manifold3.Straighten Published2.KleinModel Published2.LorentzModel

namespace Published2.Links.KleinModel

/-- **The slice at time one of the future cone is the projective model** of hyperbolic 3-space. -/
theorem coneSlice_eq : coneSlice timeForm futureCone = openBall 3 := by
  ext x
  rw [openBall, Set.mem_ofPred_eq, form_eq, neg_pos]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ one_pos⟩, h.2⟩⟩

/-- **The homeomorphism onto the slice is the official passage to the projective model**, at every
point of the upper half-space. -/
theorem coe_sliceHomeomorph (p : Hyperbolic.UpperHalfSpace) :
    (sliceHomeomorph p : Fin 4 → ℝ) = kleinPoint p := by
  rw [kleinPoint, hyperboloidPoint_eq]
  rfl

end Published2.Links.KleinModel
