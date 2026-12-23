import Canon.Lemmas.Hecke.Bead.LabelsDiagram
import Canon.Published.Young.BetaSet

/-!
# The bead configuration of an alcove diagram

The configuration `HeckeAlgebraB.Bead.labelBeads` of an alcove diagram of level `K` with at most `k`
rows is the set of the runners `Published.Young.beadRunners` that carry a bead when the diagram is
put on the abacus with `k + K` runners by its `k` beta-numbers.
-/

namespace Published.Links.BeadRunners

/-- The configuration `HeckeAlgebraB.Bead.labelBeads` of an alcove diagram is the set
`Published.Young.beadRunners` of the runners with a bead, on the abacus with `k + K` runners. -/
theorem labelBeads_eq {k K m : ℕ} (μ : KazhdanWenzl.Alc k (k + K) m) :
    HeckeAlgebraB.Bead.labelBeads μ = Young.beadRunners (k + K) k μ.1.1 :=
  Finset.image_image.symm

end Published.Links.BeadRunners
