import Canon.Lemmas.ToricCode.CodeSpace
import Canon.Published.ToricCode.SquareLattice

/-!
# The cut of the vertical edges that leave a row

On the square lattice on the torus the vertical edges that leave a given row upwards form a cut
along a horizontal loop of the dual lattice.

## Main results

* `Published.Links.ToricLoopV.loopV_eq`: `ToricCode.loopV` is the cut
  `Published.ToricCode.straightCut 1`.
-/

namespace Published.Links.ToricLoopV

/-- The chain `ToricCode.loopV` of the vertical edges that leave the row `c` upwards is the cut
`Published.ToricCode.straightCut 1 c` of the square lattice on the torus. -/
theorem loopV_eq {L : ℕ} (c : ZMod L) : _root_.ToricCode.loopV c = ToricCode.straightCut 1 c := by
  funext ⟨x, y, j⟩
  simp [_root_.ToricCode.loopV, ToricCode.straightCut, and_comm]

end Published.Links.ToricLoopV
