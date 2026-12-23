/-
Horoballs, their images under isometries and their points of the light cone.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell

/-!
# Horoballs and the light cone

A horoball determines its point of the light cone, and every isometry, also one that reverses
orientation, carries horoballs to horoballs. So the orbit of horoballs under any group of
isometries gives a set in the light cone; for a group of Möbius transformations it is the set of
the points of the products of the matrices with the coordinates.

## Main results

* `Hyperbolic.lightConePoint_eq_of_horoball_eq`: the point depends only on the horoball.
* `Hyperbolic.moebiusAtInfinity_infty_eq_of_horoball_eq`: so does the centre.
* `Hyperbolic.exists_image_horoball`: isometries carry horoballs to horoballs.
* `Hyperbolic.exists_lightConePoint_image_iff`: the orbit in the light cone for a group of Möbius
  transformations.
* `Hyperbolic.forall_lightConePoint_image_iff`: conditions on that orbit.
-/

noncomputable section

open Matrix Set ComplexConjugate
open scoped MatrixGroups

namespace Hyperbolic

open UpperHalfSpace

/-- The point of the light cone depends only on the horoball. -/
theorem lightConePoint_eq_of_horoball_eq {g h : SL(2, ℂ)} (e : horoball g = horoball h) :
    lightConePoint g = lightConePoint h :=
  columnProduct_eq_of_horoball_eq e

/-- For a group of Möbius transformations the orbit of a horoball in the light cone consists of
the points of the products of its matrices with the coordinate. -/
theorem exists_lightConePoint_image_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ moebius.range) (g : SL(2, ℂ)) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ γ ∈ Γ, ∃ g', γ '' horoball g = horoball g' ∧ lightConePoint g' = N) ↔
      ∃ h, moebius h ∈ Γ ∧ lightConePoint (h * g) = N := by
  constructor
  · rintro ⟨γ, hγ, g', hg', rfl⟩
    obtain ⟨h, rfl⟩ := hΓ hγ
    exact ⟨h, hγ, lightConePoint_eq_of_horoball_eq ((moebius_image_horoball h g).symm.trans hg')⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨moebius h, hh, h * g, moebius_image_horoball h g, rfl⟩

/-- A condition on all points of the orbit of horoballs in the light cone, for a group of Möbius
transformations, is one on the products of the matrices with the coordinates. -/
theorem forall_lightConePoint_image_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ moebius.range) (g : SL(2, ℂ)) (P : Matrix (Fin 2) (Fin 2) ℂ → Prop) :
    (∀ γ ∈ Γ, ∀ g', γ '' horoball g = horoball g' → P (lightConePoint g')) ↔
      ∀ h, moebius h ∈ Γ → P (lightConePoint (h * g)) := by
  refine ⟨fun H h hh => H _ hh _ (moebius_image_horoball h g), fun H γ hγ g' hg' => ?_⟩
  obtain ⟨h, hh, e⟩ :=
    (exists_lightConePoint_image_iff hΓ g _).1 ⟨γ, hγ, g', hg', rfl⟩
  exact e ▸ H h hh

/-- For an oriented structure the orbit of the horoballs gives in the light cone the points of
the products of the matrices over the group with the coordinates. -/
theorem CompleteStructure.forall_horoballOrbit_iff {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.Γ ≤ moebius.range) {k : ℕ} (g : Fin k → SL(2, ℂ))
    (P : Matrix (Fin 2) (Fin 2) ℂ → Prop) :
    (∀ g' ∈ S.horoballOrbit g, P (lightConePoint g')) ↔
      ∀ i h, moebius h ∈ S.Γ → P (lightConePoint (h * g i)) :=
  ⟨fun H i => (forall_lightConePoint_image_iff hS (g i) P).1 fun γ hγ g' e => H g' ⟨i, γ, hγ, e⟩,
    fun H g' ⟨i, γ, hγ, e⟩ => (forall_lightConePoint_image_iff hS (g i) P).2 (H i) γ hγ g' e⟩

/-- For an oriented structure the centres of the orbit over a level set are those of the products
of the matrices over the group with the coordinates. -/
theorem CompleteStructure.setOf_horoballOrbit_eq {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.Γ ≤ moebius.range) {k : ℕ} (g : Fin k → SL(2, ℂ))
    (P : Matrix (Fin 2) (Fin 2) ℂ → Prop) :
    {p | ∃ g' ∈ S.horoballOrbit g, moebiusAtInfinity g' OnePoint.infty = p ∧
        P (lightConePoint g')} =
      {p | ∃ i h, moebius h ∈ S.Γ ∧ moebiusAtInfinity (h * g i) OnePoint.infty = p ∧
        P (lightConePoint (h * g i))} := by
  ext p
  constructor
  · rintro ⟨g', ⟨i, γ, hγ, e⟩, hp, hP⟩
    obtain ⟨h, rfl⟩ := hS hγ
    have e' : horoball (h * g i) = horoball g' := (moebius_image_horoball h (g i)).symm.trans e
    exact ⟨i, h, hγ, (moebiusAtInfinity_infty_eq_of_horoball_eq e').trans hp,
      lightConePoint_eq_of_horoball_eq e' ▸ hP⟩
  · rintro ⟨i, h, hh, hp, hP⟩
    exact ⟨h * g i, ⟨i, moebius h, hh, moebius_image_horoball h (g i)⟩, hp, hP⟩

end Hyperbolic

end
