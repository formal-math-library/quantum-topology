import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.TwoChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Fields

/-!
# The residue on two charts of a curve

On the overlap of two charts of a smooth projective curve with fields dual to étale coordinates, the
residue of a function times the differential of the second coordinate is a functional that kills the
values of the field of the overlap and the forms that extend to one of the charts.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual`: the fields are dual to étale
  coordinates.
* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsResidue`: residues.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.exists_isResidue`.
-/

noncomputable section

open Polynomial KaehlerDifferential
open ClassicalLanglands.DetCohomology.Trace (exists_functionDuality kaehlerMap kaehlerMap_D)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- The fields of the charts are dual to étale coordinates. -/
structure IsDual (F : C.CoordinateFields) : Prop where
  exists₀ : ∃ φ : k[X] →ₐ[k] C.A₀, φ.toRingHom.Etale ∧ F.D₀ (φ X) = 1
  exists₁ : ∃ φ : k[X] →ₐ[k] C.A₁, φ.toRingHom.Etale ∧ F.D₁ (φ X) = 1

/-- A **residue** on two charts: a functional on the overlap that kills exact forms and the forms on
both charts, written with the coordinate fields. -/
structure IsResidue (E : C.CoordinateFields) (ρ : C.A →ₗ[k] k) : Prop where
  ne_zero : ρ ≠ 0
  apply_D : ∀ a, ρ (E.D a) = 0
  apply_i₀ : ∀ a, ρ (E.g * C.i₀ a) = 0
  apply_i₁ : ∀ a, ρ (C.i₁ a) = 0

/-- The field of the overlap gives the differentials in the coordinate of the second chart. -/
theorem D_eq_smul (E : C.CoordinateFields) {φ : k[X] →ₐ[k] C.A₁} (hφ : φ.toRingHom.Etale)
    (h : E.D₁ (φ X) = 1) (a : C.A) :
    KaehlerDifferential.D k C.A a = E.D a • KaehlerDifferential.D k C.A (C.i₁ (φ X)) := by
  obtain ⟨c, hc⟩ := exists_coordinateSystem φ hφ
  let _ : Algebra C.A₁ C.A := C.i₁.toRingHom.toAlgebra
  have : IsScalarTower k C.A₁ C.A := IsScalarTower.of_algebraMap_eq' C.i₁.comp_algebraMap.symm
  have := isLocalization_away (t := C.s) C.injective₁
    (.of_mul_eq_one_right _ C.mul_eq_one) C.exists_pow₁
  let c' := c.localization (Submonoid.powers C.s) C.A
  have h0 : c'.basis 0 = KaehlerDifferential.D k C.A (C.i₁ (φ X)) := by
    rw [c'.basis_apply, ← hc]
    rfl
  have hr := c'.basis.sum_repr (KaehlerDifferential.D k C.A a)
  rw [Fin.sum_univ_one, h0] at hr
  have hD := congrArg E.D.liftKaehlerDifferential hr
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, E.map₁, h, map_one, smul_eq_mul, mul_one] at hD
  rw [← hr, hD]

/-- **The residue on two charts.** -/
theorem exists_isResidue [IsAlgClosed k] [CharZero k] {E : C.CoordinateFields} (hE : E.IsDual) :
    ∃ ρ, E.IsResidue ρ := by
  obtain ⟨φ₀, -, h₀⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, h₁⟩ := hE.exists₁
  obtain ⟨P, hP, hd⟩ := exists_functionDuality C
  have hD := E.D_eq_smul hφ₁ h₁
  set w := KaehlerDifferential.D k C.A (C.i₁ (φ₁ X)) with hw
  have hρ a : (P.B 1 ∘ₗ (LinearMap.toSpanSingleton C.A _ w).restrictScalars k) a = P.B a w :=
    (hP a w).symm
  refine ⟨P.B 1 ∘ₗ (LinearMap.toSpanSingleton C.A _ w).restrictScalars k, fun h ↦ ?_, fun a ↦ ?_,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · have := congrArg E.D.liftKaehlerDifferential
      (P.nondegenerate w fun a ↦ by rw [← hρ, h, LinearMap.zero_apply])
    rw [hw, Derivation.liftKaehlerDifferential_comp_D, E.map₁, h₁, map_one, map_zero] at this
    exact one_ne_zero this
  · rw [LinearMap.comp_apply, ← hd a, hD a]
    rfl
  · rw [hρ, hP, mul_comm, mul_smul, ← hP]
    refine (P.perp₀ _).2 ⟨KaehlerDifferential.D k C.A₀ (φ₀ X), ?_⟩ a
    rw [kaehlerMap_D, hD, E.map₀, h₀, map_one, mul_one]
  · rw [hρ]
    exact (P.perp₁ _).2 ⟨KaehlerDifferential.D k C.A₁ (φ₁ X), kaehlerMap_D _ _⟩ a

end ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields

end
