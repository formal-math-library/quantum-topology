/-
Bundles with connection over the ground field in the family of a given one.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.JoinedSystems

/-!
# Bundles with connection over the ground field

Every bundle with connection over an algebraically closed field is a member of a family with
connection over a smooth domain over the ground field, and such a family has members over the ground
field.

* `ClassicalLanglands.LocalSystemPoint.exists_isJoined_isGivenBy`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

universe u

namespace ClassicalLanglands.LocalSystemPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}

/-- **Every bundle with connection is joined to one over the ground field.** -/
theorem exists_isJoined_isGivenBy [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hE : E.IsDual)
    (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F : Type u}
    [Field F] [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) (c : P.ConnectionAlongFst)
      (T₀ : TwoChartTorsor H C.toTwoChartCurve k) (D₀ : T₀.Connection E),
      IsGivenBy ⟨⟨CommAlgCat.of k k, P⟩, c⟩ D₀ ∧ σ.IsJoined ⟨⟨CommAlgCat.of k k, P⟩, c⟩ := by
  have hσ : IsField σ.toBunPoint.algebra := e.toMulEquiv.isField (Field.toIsField F)
  obtain ⟨Q, A, hA⟩ := σ.exists_isGivenBy (C := C) (F := E)
  obtain ⟨p₀, p₁, hQ, -, -⟩ := id hA
  let M := HopfAlgebra.adjointComodule k H
  let b : Module.Basis (Fin (Module.finrank k M)) k (HopfAlgebra.PointDerivation k H) :=
    Module.finBasis k M
  have hb := FDComod.coact_basis M b
  obtain ⟨R, _, _, _, _, T, f, φ, -, -⟩ := σ.exists_domain_chart hH hb hσ hQ
  obtain ⟨ρ, hρ⟩ := TwoChartCurve.CoordinateFields.exists_isResidue hE
  let := hσ.toField
  have : IsAlgClosed σ.toBunPoint.algebra := .of_ringEquiv F _ e.symm
  obtain ⟨B, _, _, _, _, _, _, TB, -, AB, x, hx, hAB, -⟩ :=
    TwoChartTorsor.exists_domain_of_connection hH hb hρ φ A
  obtain ⟨S, _, _, _, _, TS, AS, x, hx, y, T₀, D₀, hy, hAS, hD₀, -⟩ :=
    hAB.exists_smooth_family one_ne_zero
  obtain ⟨P, c, hτ⟩ := exists_isGivenBy_of_connection hE D₀
  exact ⟨P, c, T₀, D₀, hτ,
    hA.isJoined hE hτ ⟨S, _, ‹_›, _, ‹_›, TS, AS, x, y, hx, hy, hAS, hD₀⟩⟩

end ClassicalLanglands.LocalSystemPoint
