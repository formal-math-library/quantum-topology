import Canon.Lemmas.HigherFusion.Ribbon.Proofs.PictureMaps
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Slides

/-!
# Framed pictures are solidly framed constructible bundles over the 1-simplex

## Main definitions

* `HigherFusion.bundleSSet J len`: the solidly framed constructible bundles over the 1-simplex from
  the standard cell with the numbers `len` of gaps to the cell `J`.
* `HigherFusion.pictureBundle J len`: the bundle of a picture.

## Main results

* `HigherFusion.isFibreHomotopyEquivalence_pictureBundle`
-/

open CategoryTheory Simplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (halfLine)

open Region

variable (J : Cell) (len : Fin 3 → ℕ)

/-- The solidly framed constructible bundles over the 1-simplex whose special fibre is the
stratified space `M` of a standard cell and whose generic fibre is the stratified space `D` of the
cell `J`, in families over simplices of parameters.  The 1-simplex is extended to the half-line, and
the total space consists of `M`, over `0`, and of `D × (0, ∞)`.  An open part `U` of `D × (0, ∞)`
makes a neighbourhood of `M` together with it, and `ψ : U → M` is the retraction of this
neighbourhood: with the time it is a proper map to `M × (0, ∞)`, submersive in the horizontal
directions. -/
abbrev bundleSSet : SSet.{0} := mapSSet J.region (Cell.standard len).region halfLine

/-- The parameters of a bundle. -/
abbrev bundleProj : bundleSSet J len ⟶ Δ[J.dim] := mapProj _ _ _

/-- The bundle of a picture: its total space is the reversed cylinder of the picture. -/
def pictureBundle : intoSSet J len ⟶ bundleSSet J len :=
  pictureMaps J len halfLine ≫ precomp J.inclusionMap ≫ postcomp (Cell.standard len).collapseMap

/-- **Framed pictures are the solidly framed constructible bundles over the 1-simplex, up to
homotopy over the parameters.** -/
theorem isFibreHomotopyEquivalence_pictureBundle :
    IsFibreHomotopyEquivalence (intoProj J len) (bundleProj J len) (pictureBundle J len) :=
  (isFibreHomotopyEquivalence_pictureMaps J len halfLine).comp
    (isFibreHomotopyEquivalence_thin J len halfLine)

end HigherFusion

end
