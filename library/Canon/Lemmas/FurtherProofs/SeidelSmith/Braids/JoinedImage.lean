import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.ImageJoined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Joined

/-!
# The image of the Lagrangian submanifold under the monodromy

The image of the Lagrangian submanifold of data of symplectic Khovanov cohomology under the
transport along their loop is joined to it over this loop.

## Main results

* `SeidelSmith.joinedAlong_image`
-/

open SymplecticKhovanov Braid FurtherProofs.SeidelSmith KhovanovStudies.SymplecticKhovanov

namespace SeidelSmith

variable {m : ℕ} {β : BraidGroup m} {x : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x x}

/-- The configuration of the points of data. -/
theorem isConfigurationOf_points (D : InvariantData m β) (hp : HasTrace D.loop p) :
    IsConfigurationOf (fun k => (D.points k : ℂ)) x := by
  simpa [D.isBraidLoop.1.2.1] using hp 0

/-- **The image of the Lagrangian submanifold of data is joined to it** along their loop. -/
theorem joinedAlong_image (hm : 1 ≤ m) (D : InvariantData m β) (hp : HasTrace D.loop p) :
    JoinedAlong p D.lagrangian D.grading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading :=
  ⟨D.loop, p, D.isBraidLoop.1.1, hp, .refl p, areJoined_image hm D⟩

end SeidelSmith
