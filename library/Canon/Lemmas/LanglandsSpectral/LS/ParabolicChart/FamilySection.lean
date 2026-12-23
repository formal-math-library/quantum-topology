import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Point

/-!
# Sections of the bundle of orbit closures of a family

For a family of torsors on a two-chart curve a section of the bundle of affine orbit closures of an
orbit chart is a pair of equivariant maps from the functions of the chart to those of the torsors
over the two charts that agree on the overlap.

## Main definitions and results

* `LanglandsSpectral.OrbitChart.IsFamilySection`: these pairs.
* `LanglandsSpectral.OrbitChart.IsFamilySection.map`: their images under maps of families.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π) {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R]

/-- A section of the bundle of orbit closures of a family. -/
structure IsFamilySection (T : TwoChartTorsor H C R) (ψ₀ : O.Q →ₐ[k] T.P₀.A)
    (ψ₁ : O.Q →ₐ[k] T.P₁.A) : Prop where
  /-- The map over the first chart is equivariant. -/
  isEquivariant₀ : O.coaction.IsEquivariant T.P₀.coaction ψ₀.toLinearMap
  /-- The map over the second chart is equivariant. -/
  isEquivariant₁ : O.coaction.IsEquivariant T.P₁.coaction ψ₁.toLinearMap
  /-- They agree on the overlap. -/
  glue : T.ι₀.toAlgHom.comp ψ₀ = T.ι₁.toAlgHom.comp ψ₁

variable {O}

/-- The image of a section under a map of families is a section. -/
theorem IsFamilySection.map {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {ψ₀ : O.Q →ₐ[k] T.P₀.A}
    {ψ₁ : O.Q →ₐ[k] T.P₁.A} (hψ : O.IsFamilySection T ψ₀ ψ₁) (h : TwoChartTorsor.Hom f T T') :
    O.IsFamilySection T' (h.map₀.comp ψ₀) (h.map₁.comp ψ₁) where
  isEquivariant₀ := by
    rw [AlgHom.comp_toLinearMap]
    exact h.isEquivariant₀.comp hψ.isEquivariant₀
  isEquivariant₁ := by
    rw [AlgHom.comp_toLinearMap]
    exact h.isEquivariant₁.comp hψ.isEquivariant₁
  glue := by
    rw [← AlgHom.comp_assoc, ← h.comm₀, AlgHom.comp_assoc, hψ.glue, ← AlgHom.comp_assoc, h.comm₁,
      AlgHom.comp_assoc]

end LanglandsSpectral.OrbitChart
