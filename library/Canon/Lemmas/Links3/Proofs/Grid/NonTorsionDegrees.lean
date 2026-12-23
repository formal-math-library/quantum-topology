import Canon.Lemmas.Grid.TauMove
import Canon.Published3.Grid.NonTorsionDegrees

/-!
# Alexander gradings of non-torsion classes

## Main results

* `Published3.Links.nonTorsionDegrees_eq`: the set of gradings from which the proof of the
  invariance of `τ` reads the invariant is the official one.
-/

namespace Published3.Links

/-- **Non-torsion classes**: the set of their Alexander gradings in the proof of the invariance of
`τ` is the official set `Published3.Grid.nonTorsionDegrees`. -/
theorem nonTorsionDegrees_eq {n : ℕ} (G : _root_.Grid.Diagram n) :
    G.nonTorsionDegrees = Grid.nonTorsionDegrees G := rfl

end Published3.Links
