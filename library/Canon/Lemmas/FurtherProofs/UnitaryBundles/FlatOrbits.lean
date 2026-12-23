/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms

/-!
# The points of a flat bundle in a universal family

The flat bundle of a representation is a member of the universal family exactly at the points of
one orbit of the group of changes of frames.

## Main results

* `UnitaryBundles.Cover.isFlatAt_iff_of_hom`: isomorphic members are flat for the same
  representations.
* `UnitaryBundles.Cover.IsFlatAt.isFlatAt_iff`: the points of one representation are one orbit.
-/

noncomputable section

open BundleQuotient
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C} {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}

/-- Isomorphic members of two families are flat for the same representations. -/
theorem Cover.isFlatAt_iff_of_hom {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra ℂ R'] {T : TwoChartTorsor A C R} {T' : TwoChartTorsor A C R'}
    {T₀ : TwoChartTorsor A C ℂ} {χ : R →ₐ[ℂ] ℂ} {χ' : R' →ₐ[ℂ] ℂ}
    (h : Nonempty (TwoChartTorsor.Hom χ T T₀)) (h' : Nonempty (TwoChartTorsor.Hom χ' T' T₀)) :
    U.IsFlatAt ι ρ T χ ↔ U.IsFlatAt ι ρ T' χ' := by
  obtain ⟨⟨h⟩, ⟨h'⟩⟩ := h, h'
  exact (isFlatAt_comp_iff h (AlgHom.id ℂ ℂ)).trans (isFlatAt_comp_iff h' (AlgHom.id ℂ ℂ)).symm

/-- **The points of one representation are one orbit.** -/
theorem Cover.IsFlatAt.isFlatAt_iff {D : Setting C A} {l : Fin (D.r * D.e) → Fin D.r → ℂ}
    {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L] [HopfAlgebra ℂ L]
    {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
    {x y : B →ₐ[ℂ] ℂ} (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x) :
    U.IsFlatAt ι ρ T y ↔ ∃ s : L →ₐ[ℂ] ℂ, y = hP.translate x s := by
  constructor
  · intro hy
    obtain ⟨T', ⟨h⟩⟩ := T.exists_hom y
    obtain ⟨h'⟩ := hx.nonempty_hom ((isFlatAt_comp_iff h (AlgHom.id ℂ ℂ)).1 hy)
    exact hT.exists_eq_translate hγ hv h' h
  · rintro ⟨s, rfl⟩
    obtain ⟨T', ⟨h⟩⟩ := T.exists_hom x
    obtain ⟨h', -⟩ := hv ℂ x s T' h
    exact (isFlatAt_iff_of_hom ⟨h⟩ ⟨h'⟩).1 hx

end UnitaryBundles
