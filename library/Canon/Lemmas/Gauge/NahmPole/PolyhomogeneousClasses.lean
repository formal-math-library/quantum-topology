/-
Polyhomogeneity of fields that are given up to null sets.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.FurtherNotions.NahmPole.CoreDomain
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ChartTransfer

/-!
# Polyhomogeneous classes of fields

A square integrable field is a class of functions up to null sets.  It is polyhomogeneous when one
of its representatives is; for a continuous field that is the field itself.

* `KapustinWitten.Atlas.isPolyhomogeneousIn_iff`.
-/

open MeasureTheory
open scoped Manifold ContDiff

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- A pair of one-forms that is continuous for `y > 0` is polyhomogeneous up to null sets exactly
when it is polyhomogeneous. -/
theorem Atlas.isPolyhomogeneousIn_iff [FiniteDimensional ℝ 𝔸] (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hψ : ContinuousOn ψ (𝒰.region c)) :
    𝒰.IsPolyhomogeneousIn c ψ ↔ IsPolyhomogeneousOn (𝒰.coreDomain c) ψ := by
  refine ⟨fun ⟨f, hf, h⟩ => ?_, fun h => ⟨ψ, .rfl, h⟩⟩
  obtain ⟨O, hO, hOc⟩ := FurtherNotions.NahmPole.exists_isOpen_coreDomain 𝒰 c
  have he := Measure.eqOn_open_of_ae_eq hf (𝒰.isOpen_region c) hψ h.2.1.continuousOn
  rw [hOc] at h ⊢
  exact StatementNotions.isPolyhomogeneousOn_congr_upperPart hO h fun z hz =>
    (he ⟨hOc.ge ⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩).symm

end KapustinWitten
