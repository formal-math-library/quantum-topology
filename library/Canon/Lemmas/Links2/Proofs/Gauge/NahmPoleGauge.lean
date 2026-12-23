/-
The form of a change of trivialisation in the coordinates of an atlas.
-/
import Canon.Lemmas.Gauge.NahmPole.JetChange
import Canon.Published2.GaugeTheory.PureGauge

/-!
# The form of a change of trivialisation

Let `𝒰` be an atlas of a four-manifold with trivialisations of a bundle of matrices.  On the overlap
of the charts `c` and `d` the transition `τ` between their trivialisations is a function of the
coordinates of `c`, and the components of the form `τ⁻¹ dτ` are `KapustinWitten.Atlas.gaugeForm`.
This is the pure gauge connection form `Published2.GaugeTheory.pureGauge` of `τ`.

## Main results

* `Published2.Links.Gauge.gaugeForm_eq_pureGauge`: the two forms agree on the overlap.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Gauge

universe w

open KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **The form of a change of trivialisation.**  On the overlap of two charts the components of the
form `τ⁻¹ dτ` are the values of the pure gauge connection form of the transition `τ` on the
coordinate vectors. -/
theorem gaugeForm_eq_pureGauge (𝒰 : Atlas P o) {c d : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.overlap c d) (μ : Fin 4) :
    𝒰.gaugeForm c d z μ =
      GaugeTheory.pureGauge 𝓘(ℝ, Coord) (𝒰.gauge c d) z ![(Pi.single μ 1 : Coord)] := by
  obtain ⟨h1, h2⟩ := 𝒰.gauge_mul_inverse hz
  have hinv : Ring.inverse (𝒰.gauge c d z) =
      P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) :=
    Ring.inverse_unit ⟨𝒰.gauge c d z, _, h2, h1⟩
  have hd : (mfderiv 𝓘(ℝ, Coord) 𝓘(ℝ, 𝔸) (𝒰.gauge c d) z : Coord →L[ℝ] 𝔸) =
      fderiv ℝ (𝒰.gauge c d) z := mfderiv_eq_fderiv
  exact (congrArg₂ (fun a (L : Coord →L[ℝ] 𝔸) => a * L (Pi.single μ 1)) hinv hd).symm

end Published2.Links.Gauge
