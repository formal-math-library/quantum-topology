import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Proofs.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Points

/-!
# The stratified spaces of cells as solidly framed manifolds

## Main definitions

* `HigherFusion.Cell.solidManifold`: the stratified space of a cell, with the framing of `ℝ³`.
-/

noncomputable section

namespace HigherFusion.Cell

/-- The stratified space of a cell as a solidly framed manifold with walls: the part of its strand
region between the first and the last wall, with the frame of `ℝ³`. -/
def solidManifold (J : Cell) : WalledBundle.SolidChain (.simplex J.dim) 0 0 :=
  .ofFamily (Cell.region J).family J.isBoundedManifold_region.isManifold
    J.isBoundedManifold_region.isFibreBundle

end HigherFusion.Cell

end
