/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Extensions
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# Flat bundles with central holonomy around a point

A representation of the fundamental group of a closed surface minus a point, with central holonomy
around the point, gives a vector bundle of non-zero degree on the closed surface.  The homomorphisms
between two such bundles with the same holonomy are the sections of a flat bundle, so we describe
every one of them by its homomorphisms from a fixed one.

## Main definitions

* `TwistedModuli.IsFlatHom`: homomorphisms between two bundles over a chart.
* `TwistedModuli.IsScalarFrame`: frames of one bundle over a chart, up to scalars.
* `TwistedModuli.IsProjectiveFrame`: the same over two charts.
* `TwistedModuli.IsTwistedFlat`: matrices that glue the bundle of a representation.
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles
open ClassicalLanglands.Picard (TwoChartCurve)
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open scoped MatrixGroups

namespace TwistedModuli

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}

/-- The function `f` off `D` is a homomorphism from the bundle of `ρ₀` to the bundle of `ρ`, with
poles in `D`. -/
structure IsFlatHom (j : RelatorGroup g →* SL(2, ℝ)) (ρ₀ ρ : centralHolonomyVariety g _ ζ)
    {D : Set ℍ} (f : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ) : Prop where
  exists_hasPoles : ∀ a b, ∃ k, HasPoles k fun z => f z a b
  apply_smul : ∀ x (z z' : {z // z ∉ D}), j (.of x) • z.1 = z' →
    f z' * (ρ₀.1 (some x)).1 = (ρ.1 (some x)).1 * f z

variable {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}

/-- The matrices `e z` are frames of the bundle of `ρ₀` off `D`, up to scalars. -/
structure IsScalarFrame (j : RelatorGroup g →* SL(2, ℝ)) (ρ₀ : centralHolonomyVariety g _ ζ)
    {D : Set ℍ} (e : {z // z ∉ D} → GL (Fin n) ℂ) : Prop where
  exists_hasPoles : ∀ a b c d, ∃ k, HasPoles k fun z => (e z).1 a b * (e z)⁻¹.1 c d
  apply_smul : ∀ x (z z' : {z // z ∉ D}), j (.of x) • z.1 = z' →
    ∃ r : ℂ, (e z').1 = r • ((ρ₀.1 (some x)).1 * (e z).1)

/-- The matrices `e₀ z` and `e₁ z` are frames of the bundle of `ρ₀` over the two charts, up to
scalars, and `G` glues them. -/
structure IsProjectiveFrame (U : Cover j C) (ρ₀ : centralHolonomyVariety g _ ζ)
    (e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ) (e₁ : {z // z ∉ U.D₁} → GL (Fin n) ℂ)
    (G : GL (Fin n) C.A) : Prop where
  isScalarFrame₀ : IsScalarFrame j ρ₀ e₀
  isScalarFrame₁ : IsScalarFrame j ρ₀ e₁
  eq_smul : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, ∃ r : ℂ,
    (e₁ ⟨z, fun h => z.2 (.inr h)⟩).1 = r • ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 * G.1.map (U.v z))

/-- The matrix `M` glues the bundle of `ρ`: over the charts it has frames of determinant one, if
`e₀` and `G` are as in `IsProjectiveFrame`. -/
def IsTwistedFlat (U : Cover j C) (ρ₀ : centralHolonomyVariety g _ ζ)
    (e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ) (G : GL (Fin n) C.A) (ρ : centralHolonomyVariety g _ ζ)
    (M : Matrix (Fin n) (Fin n) C.A) : Prop :=
  ∃ (h₀ : {z // z ∉ U.D₀} → Matrix (Fin n) (Fin n) ℂ)
    (h₁ : {z // z ∉ U.D₁} → Matrix (Fin n) (Fin n) ℂ),
    IsFlatHom j ρ₀ ρ h₀ ∧ IsFlatHom j ρ₀ ρ h₁ ∧ (∀ z, (h₀ z).det = 1) ∧ (∀ z, (h₁ z).det = 1) ∧
      ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, h₁ ⟨z, fun h => z.2 (.inr h)⟩ =
        h₀ ⟨z, fun h => z.2 (.inl h)⟩ * ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1)

end TwistedModuli
