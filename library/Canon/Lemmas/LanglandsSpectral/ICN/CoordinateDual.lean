import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Fields dual to étale coordinates

An étale map from the line gives an algebra one coordinate, so a field dual to it.  The field
extends to every localisation, where every other derivation is a multiple of it; so on two charts
of a curve the fields dual to the coordinates differ on the overlap by a unit.

## Main results

* `LanglandsSpectral.exists_coordinateLine`: the coordinate.
* `LanglandsSpectral.exists_dualFields`: the fields on the two charts.
-/

noncomputable section

open Polynomial DerivedGeometry ClassicalLanglands.Picard
open scoped TensorProduct

universe u

namespace LanglandsSpectral

variable {k : Type u} [Field k]

/-- An étale map from the line is a coordinate. -/
theorem exists_coordinateLine {A : Type u} [CommRing A] [Algebra k A] (φ : k[X] →ₐ[k] A)
    (hφ : φ.toRingHom.Etale) : ∃ c : CoordinateSystem k A (Fin 1), c.coord 0 = φ X := by
  let _ : Algebra k[X] A := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale k[X] A := hφ
  refine ⟨⟨fun _ => φ X, ((CoordinateSystem.polynomialLine k).basis.baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] A), fun i => ?_⟩, rfl⟩
  simp [(CoordinateSystem.polynomialLine k).basis_apply]
  rfl

/-- An injective map that inverts `t` and has every value times a power of `t` in its image is a
localisation away from `t`. -/
theorem isLocalization_overlap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {t : A}
    (hinj : Function.Injective (algebraMap A B)) (ht : IsUnit (algebraMap A B t))
    (hsurj : ∀ b, ∃ n : ℕ, algebraMap A B t ^ n * b ∈ (algebraMap A B).range) :
    IsLocalization.Away t B :=
  IsLocalization.Away.mk t ht (fun b ↦ (hsurj b).imp fun _ ⟨a, ha⟩ ↦ ⟨a, mul_comm _ b ▸ ha.symm⟩)
    fun _ _ h ↦ ⟨0, by simpa using hinj h⟩

/-- The field dual to a coordinate extends along a localisation, and spans the derivations there. -/
theorem exists_extendedField {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (i : A →ₐ[k] B) (hinj : Function.Injective i) {t : A} (ht : IsUnit (i t))
    (hsurj : ∀ b, ∃ n : ℕ, i t ^ n * b ∈ i.toRingHom.range) (c : CoordinateSystem k A (Fin 1)) :
    ∃ E : Derivation k B B, (∀ a, E (i a) = i (c.deriv 0 a)) ∧
      ∀ D : Derivation k B B, D = D (i (c.coord 0)) • E := by
  let _ : Algebra A B := i.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have := isLocalization_overlap (t := t) hinj ht hsurj
  refine ⟨_, c.deriv_localization (Submonoid.powers t) B 0, fun D ↦ ?_⟩
  refine ((c.localization (Submonoid.powers t) B).derivation_eq_sum D).trans ?_
  rw [Fin.sum_univ_one]
  rfl

/-- **The fields dual to coordinates of the two charts.** -/
theorem exists_dualFields (C : TwoChartCurve k) (φ₀ : k[X] →ₐ[k] C.A₀) (φ₁ : k[X] →ₐ[k] C.A₁)
    (h₀ : φ₀.toRingHom.Etale) (h₁ : φ₁.toRingHom.Etale) :
    ∃ F : C.CoordinateFields, F.D₀ (φ₀ X) = 1 ∧ F.D₁ (φ₁ X) = 1 := by
  obtain ⟨c₀, e₀⟩ := exists_coordinateLine φ₀ h₀
  obtain ⟨c₁, e₁⟩ := exists_coordinateLine φ₁ h₁
  obtain ⟨E, hE, hE'⟩ := exists_extendedField C.i₀ C.injective₀
    (.of_mul_eq_one _ C.mul_eq_one) C.exists_pow₀ c₀
  obtain ⟨D, hD, hD'⟩ := exists_extendedField C.i₁ C.injective₁
    (.of_mul_eq_one_right _ C.mul_eq_one) C.exists_pow₁ c₁
  have hy : D (C.i₁ (c₁.coord 0)) = 1 := by rw [hD, c₁.deriv_coord, if_pos rfl, map_one]
  have key : D (C.i₀ (c₀.coord 0)) * E (C.i₁ (c₁.coord 0)) = 1 := by
    simpa [hy] using (congrArg (· (C.i₁ (c₁.coord 0))) (hE' D)).symm
  exact ⟨⟨c₀.deriv 0, c₁.deriv 0, D, Units.mkOfMulEqOne _ _ key,
    fun a ↦ (DFunLike.congr_fun (hE' D) _).trans (by simp [hE]), hD⟩,
    by simp [← e₀], by simp [← e₁]⟩

end LanglandsSpectral

end
