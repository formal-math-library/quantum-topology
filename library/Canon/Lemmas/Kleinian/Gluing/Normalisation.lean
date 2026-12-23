/-
Gluing data in the normalisations of a setting of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.Oriented
import Canon.Lemmas.Kleinian.Gluing.Setup

/-!
# Normalisations of gluing data

A setting of the gluing map is a normalisation of gluing data with given gluing homeomorphisms of
the sphere when Möbius transformations, one for each group, carry the groups, the complements of
the domains, the discs and these homeomorphisms to those of the setting.  For oriented data the
homeomorphisms are those of the original discs moved to the copies.

## Main definitions

* `Kleinian.Gluing.GluingData.orientedGlue`: the gluing homeomorphisms of the oriented data.
* `Kleinian.Gluing.Setup.IsNormalisation`: the relation.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing

/-- Gluing homeomorphisms moved to the discs of the oriented data. -/
def GluingData.orientedGlue {I J : Type*} {𝒢 : GluingData I J} (hv : 𝒢.IsValid)
    (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ) (y : 𝒢.OrientedDiscs) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (sphereHomeomorph (𝒢.discMove y)⁻¹).trans
    ((Φ (𝒢.discBase y)).trans (sphereHomeomorph (𝒢.discMove ((𝒢.oriented hv).τ y))))

/-- The values of the moved homeomorphisms. -/
theorem GluingData.orientedGlue_apply {I J : Type*} {𝒢 : GluingData I J} (hv : 𝒢.IsValid)
    (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ) (y : 𝒢.OrientedDiscs) (u : OnePoint ℂ) :
    𝒢.orientedGlue hv Φ y u = sphereMap (𝒢.discMove ((𝒢.oriented hv).τ y))
      (Φ (𝒢.discBase y) (sphereMap (𝒢.discMove y)⁻¹ u)) := rfl

/-- The setting `S` is the data `ℋ` with the gluing homeomorphisms `Φ`, seen in the normalisations
`n`: these carry the groups, the complements of the domains, the discs and the homeomorphisms to
those of `S`. -/
structure Setup.IsNormalisation {I J : Type*} (S : Setup I J) (ℋ : GluingData I J)
    (n : I → SL(2, ℂ)) (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop where
  /-- The discs belong to the same groups. -/
  piece_eq : ∀ y, S.piece y = ℋ.piece y
  /-- The pairings agree. -/
  τ_eq : ∀ y, S.τ y = ℋ.τ y
  /-- The groups go to the groups. -/
  mem_group : ∀ (i : I) (g : SL(2, ℂ)),
    ((n i * g * (n i)⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
      (S.frame i).group ↔ moebius g ∈ ℋ.G i
  /-- The complements of the domains go to the invariant sets. -/
  mem_boundary : ∀ i u, moebiusAtInfinity (n i) u ∈ (S.frame i).boundary ↔ u ∈ (ℋ.domain i)ᶜ
  /-- The discs go to the discs. -/
  disc_eq : ∀ y, (fun u => sphereMoebius (S.chart y) (moebiusAtInfinity (n (ℋ.piece y)) u)) ''
    ℋ.U y = (↑) '' S.disc y
  /-- The homeomorphisms go to the gluing maps. -/
  glue_eq : ∀ y u, (S.glue y).onePointCongr
      (sphereMoebius (S.chart y) (moebiusAtInfinity (n (ℋ.piece y)) u)) =
    sphereMoebius (S.chart (ℋ.τ y)) (moebiusAtInfinity (n (ℋ.piece (ℋ.τ y))) (Φ y u))

end Kleinian.Gluing
