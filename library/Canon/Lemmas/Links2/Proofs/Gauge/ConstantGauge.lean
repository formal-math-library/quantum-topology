/-
Constant gauge transformations.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Published2.GaugeTheory.GaugeGroup

/-!
# Constant gauge transformations

The constant gauge transformation `Gauge.GaugeTransformation.const` takes an element of the group
of matrices that is invertible, with the inverse `Ring.inverse` in the group.  The official
`Published2.GaugeTheory.constantGauge` takes a unit of the algebra that lies in the group together
with its inverse.  These are the same elements, and they give the same gauge transformations.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- **Constant gauge transformations.**  For every invertible element `a` of the group `G` whose
inverse lies in `G`, the two constant gauge transformations with the value `a` are equal. -/
theorem const_eq_constantGauge (a : 𝔸) (ha : a ∈ G) (hu : IsUnit a) (hinv : Ring.inverse a ∈ G) :
    GaugeTransformation.const I M a ha hu hinv =
      constantGauge I M hu.unit ha (by rwa [← Ring.inverse_unit]) := rfl

/-- Every official constant gauge transformation is one of these. -/
theorem constantGauge_eq_const (a : 𝔸ˣ) (ha : (a : 𝔸) ∈ G) (ha' : (↑a⁻¹ : 𝔸) ∈ G) :
    constantGauge I M a ha ha' =
      GaugeTransformation.const I M (a : 𝔸) ha a.isUnit (by rwa [Ring.inverse_unit]) := rfl

end Published2.Links.Gauge
