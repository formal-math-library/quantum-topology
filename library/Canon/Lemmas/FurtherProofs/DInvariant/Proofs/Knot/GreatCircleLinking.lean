import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.LinkingHomology

/-!
# Linking with the great circle and winding around it

The group of the great circle `x₂ = x₃ = 0` of the 3-sphere is infinite cyclic: the integer of a
loop of the complement is the number of times its last two coordinates wind around the origin.
The linking number with the great circle, defined by the integral of Gauss after stereographic
projection, is another such integer.  The two agree: both are homomorphisms on the fundamental
group of the complement of the projected circle in `ℝ³`, this group is generated in homology by
a meridian, and both take the value `1` on one explicit curve.

Hence, for every tube of the great circle, the framing read in the group of the circle is the
linking number of the circle with the parallel of the tube.

## Main results

* `FurtherProofs.DInvariant.Knot.linkingHom_mulEquivOfPath`: the linking homomorphism of a closed
  curve does not depend on the base point. -/

open scoped Manifold ContDiff unitInterval

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

/-- The linking homomorphism of a closed curve does not depend on the base point: carrying a
class along a path of the complement does not change its value. -/
theorem linkingHom_mulEquivOfPath {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {b b' : ↥(Set.range K)ᶜ} (δ : Path b b')
    (g : FundamentalGroup ↥(Set.range K)ᶜ b) :
    linkingHom hK hp b' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      linkingHom hK hp b g := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  show AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.map (solidAngleMap hK hp) b'
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)) =
    AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.map (solidAngleMap hK hp) b g)
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    AddCircle.fundamentalGroupEquiv_mulEquivOfPath]

end FurtherProofs.DInvariant.Knot
