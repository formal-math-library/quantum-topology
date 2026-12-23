/-
The coordinate fields of two charts with étale coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates

/-!
# The fields dual to coordinates on two charts

Each chart of a two-chart curve with an étale coordinate has the field dual to it. Both extend to
the overlap, a localisation of either chart, where they differ by a unit.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_coordinateFields`.
-/

noncomputable section

open Polynomial DerivedGeometry

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k]

/-- A restriction to an overlap inverting one function is a localisation away from it. -/
theorem isLocalization_away {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {t : A}
    (hinj : Function.Injective (algebraMap A B)) (ht : IsUnit (algebraMap A B t))
    (hsurj : ∀ b, ∃ n : ℕ, algebraMap A B t ^ n * b ∈ (algebraMap A B).range) :
    IsLocalization.Away t B :=
  IsLocalization.Away.mk t ht (fun b ↦ by
    obtain ⟨n, a, ha⟩ := hsurj b
    exact ⟨n, a, by rw [mul_comm]; exact ha.symm⟩) fun a b h ↦ ⟨0, by simpa using hinj h⟩

/-- The line mapped to an algebra by an étale coordinate gives it a coordinate system. -/
theorem exists_coordinateSystem {A : Type u} [CommRing A] [Algebra k A] (φ : k[X] →ₐ[k] A)
    (hφ : φ.toRingHom.Etale) : ∃ c : CoordinateSystem k A (Fin 1), c.coord 0 = φ X := by
  let _ : Algebra k[X] A := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale k[X] A := hφ
  exact ⟨(CoordinateSystem.polynomialLine k).ofFormallyEtale A, rfl⟩

/-- **The fields dual to coordinates of the two charts.** -/
theorem exists_coordinateFields (C : TwoChartCurve k) (φ₀ : k[X] →ₐ[k] C.A₀)
    (φ₁ : k[X] →ₐ[k] C.A₁) (h₀ : φ₀.toRingHom.Etale) (h₁ : φ₁.toRingHom.Etale) :
    ∃ F : C.CoordinateFields, F.D₀ (φ₀ X) = 1 ∧ F.D₁ (φ₁ X) = 1 := by
  obtain ⟨c₀, e₀⟩ := exists_coordinateSystem φ₀ h₀
  obtain ⟨c₁, e₁⟩ := exists_coordinateSystem φ₁ h₁
  have hs : IsUnit (C.i₁ C.s) := .of_mul_eq_one_right _ C.mul_eq_one
  have ht : IsUnit (C.i₀ C.t) := .of_mul_eq_one _ C.mul_eq_one
  obtain ⟨E, hE, hE'⟩ : ∃ E : Derivation k C.A C.A, (∀ a, E (C.i₀ a) = C.i₀ (c₀.deriv 0 a)) ∧
      ∀ D : Derivation k C.A C.A, D = D (C.i₀ (φ₀ X)) • E := by
    let _ : Algebra C.A₀ C.A := C.i₀.toRingHom.toAlgebra
    have : IsScalarTower k C.A₀ C.A := IsScalarTower.of_algebraMap_eq' C.i₀.comp_algebraMap.symm
    have := isLocalization_away (t := C.t) C.injective₀ ht C.exists_pow₀
    refine ⟨(c₀.localization (Submonoid.powers C.t) C.A).deriv 0,
      c₀.deriv_localization (Submonoid.powers C.t) C.A 0, fun D ↦ ?_⟩
    refine ((c₀.localization (Submonoid.powers C.t) C.A).derivation_eq_sum D).trans ?_
    rw [Fin.sum_univ_one, ← e₀]
    rfl
  obtain ⟨D, hD, hD'⟩ : ∃ D : Derivation k C.A C.A, (∀ a, D (C.i₁ a) = C.i₁ (c₁.deriv 0 a)) ∧
      ∀ E : Derivation k C.A C.A, E = E (C.i₁ (φ₁ X)) • D := by
    let _ : Algebra C.A₁ C.A := C.i₁.toRingHom.toAlgebra
    have : IsScalarTower k C.A₁ C.A := IsScalarTower.of_algebraMap_eq' C.i₁.comp_algebraMap.symm
    have := isLocalization_away (t := C.s) C.injective₁ hs C.exists_pow₁
    refine ⟨(c₁.localization (Submonoid.powers C.s) C.A).deriv 0,
      c₁.deriv_localization (Submonoid.powers C.s) C.A 0, fun E ↦ ?_⟩
    refine ((c₁.localization (Submonoid.powers C.s) C.A).derivation_eq_sum E).trans ?_
    rw [Fin.sum_univ_one, ← e₁]
    rfl
  have hy : D (C.i₁ (φ₁ X)) = 1 := by rw [hD, ← e₁, c₁.deriv_coord, if_pos rfl, map_one]
  have key : D (C.i₀ (φ₀ X)) * E (C.i₁ (φ₁ X)) = 1 := by
    have := congrArg (· (C.i₁ (φ₁ X))) (hE' D)
    simpa [hy] using this.symm
  refine ⟨⟨c₀.deriv 0, c₁.deriv 0, D, Units.mkOfMulEqOne _ _ key, fun a ↦ ?_, hD⟩, ?_, ?_⟩
  · exact (DFunLike.congr_fun (hE' D) _).trans (by simp [hE])
  · simp [← e₀]
  · simp [← e₁]

end ClassicalLanglands.Picard.TwoChartCurve

end
