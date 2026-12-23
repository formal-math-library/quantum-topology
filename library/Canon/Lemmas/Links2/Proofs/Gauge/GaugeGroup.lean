/-
The group of gauge transformations, and extensions to a larger structure group: the versions of the
library's lemmas and the official ones.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Gauge.StabilizerComponents
import Canon.Published2.GaugeTheory.GaugeGroup

/-!
# Gauge transformations of the special linear group and of a smaller structure group

The gauge transformations of the trivial principal `SL(n, ℂ)`-bundle over a manifold have the
product `Gauge.GaugeTransformation.mulSL` and the inverse `Gauge.GaugeTransformation.invSL`, given
by the adjugate matrices.  They are the product and the inverse of the group
`Published2.GaugeTheory.gaugeGroup`.

For groups of matrices `G ≤ G'`, `Gauge.GaugeTransformation.ofLE` and `Gauge.Connection.ofLE` read a
gauge transformation and a connection of the group `G` in `G'`.  They are the extensions
`Published2.GaugeTheory.extendGauge` and `Published2.GaugeTheory.extendConnection`: the functions are
equal, for every manifold, every normed algebra and every pair of groups in it.

## Main results

* `Published2.Links.Gauge.mulSL_eq_mul`, `Published2.Links.Gauge.invSL_eq_inv`: products and
  inverses.
* `Published2.Links.Gauge.gaugeTransformation_ofLE_eq`: `Gauge.GaugeTransformation.ofLE` and
  `Published2.GaugeTheory.extendGauge` are equal.
* `Published2.Links.Gauge.connection_ofLE_eq`: `Gauge.Connection.ofLE` and
  `Published2.GaugeTheory.extendConnection` are equal.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section SpecialLinear

variable {n : ℕ}

/-- The product of two gauge transformations of the special linear group is their product in the
group of gauge transformations. -/
theorem mulSL_eq_mul (g h : GaugeTransformation I M (specialLinearMker n)) :
    g.mulSL h = (gaugeGroup I M (specialLinearMker n)).mul g h := rfl

/-- **Inverses.**  The inverse of a gauge transformation of the special linear group is its inverse
in the group of gauge transformations. -/
theorem invSL_eq_inv (g : GaugeTransformation I M (specialLinearMker n)) :
    g.invSL = (gaugeGroup I M (specialLinearMker n)).inv g := by
  have h : ∀ x, (g x).adjugate = Ring.inverse (g x) := fun x => by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact (Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, g.det_eq_one, one_smul])).symm
  exact GaugeTransformation.ext_apply h

end SpecialLinear

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G G' : Submonoid 𝔸}

/-- **Gauge transformations.**  For groups of matrices `G ≤ G'`, reading the gauge transformations of
`G` in `G'` and extending them to `G'` are the same function. -/
theorem gaugeTransformation_ofLE_eq (h : G ≤ G') :
    (Gauge.GaugeTransformation.ofLE h : GaugeTransformation I M G → GaugeTransformation I M G') =
      Published2.GaugeTheory.extendGauge h := rfl

/-- **Connections.**  For groups of matrices `G ≤ G'`, reading the connections on the trivial
`G`-bundle in `G'` and extending them to the trivial `G'`-bundle are the same function. -/
theorem connection_ofLE_eq (h : G ≤ G') :
    (Gauge.Connection.ofLE h : Connection I M G → Connection I M G') =
      Published2.GaugeTheory.extendConnection h := rfl

end Published2.Links.Gauge
