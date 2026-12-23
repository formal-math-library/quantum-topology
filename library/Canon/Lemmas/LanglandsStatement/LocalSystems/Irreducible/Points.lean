/-
Irreducible local systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemEquivalence

/-!
# Irreducible local systems

A family of local systems on a curve is irreducible if its members over fields are.

## Main definition and result

* `ClassicalLanglands.LocalSystemPoint.IsIrreducible`
* `ClassicalLanglands.LocalSystemPoint.isIrreducible_of_forall`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module TensorProduct ClassicalLanglands
  ClassicalLanglands.BunG LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (PointDerivation adjointCoact)

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  (E : C.toTwoChartCurve.CoordinateFields) {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- A family of local systems is *irreducible* if its connection on two charts is. -/
def IsIrreducible (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : Prop :=
  ∃ (T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra) (D : T.Connection E),
    A.IsGivenBy D ∧ D.IsIrreducible hb

variable {E hb}

/-- **A family is irreducible if its members are.** -/
theorem isIrreducible_of_forall (hE : E.IsDual)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : ∀ B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField B.toBunPoint.algebra → Nonempty (A ⟶ B) → B.IsIrreducible E hb) :
    A.IsIrreducible E hb := by
  obtain ⟨Θ, _, ⟨i⟩, hΘ⟩ := TwoChartSystem.exists_isEquivalence (H := H) (X := X) hE
  obtain ⟨T, D, hD⟩ := A.exists_isGivenBy (F := E)
  refine ⟨T, D, hD, fun {K F _ _ _ _ _ _ _ x T'} s {A' ψ δ D'} hD' hs hψ hr N hN => ?_⟩
  let S : TwoChartSystem H E := ⟨⟨A.toBunPoint.algebra, T⟩, D⟩
  let S' : TwoChartSystem H E := ⟨⟨.of k K, T'⟩, A'⟩
  let m : S ⟶ S' := ⟨⟨CommAlgCat.ofHom x, s⟩, hs⟩
  obtain ⟨e⟩ := hΘ A hD
  have hK : IsField (Θ.obj S').toBunPoint.algebra :=
    (CommAlgCat.algEquivOfIso (i.app S')).toMulEquiv.isField (Field.toIsField K)
  obtain ⟨T₁, D₁, h₁, h₂⟩ := h (Θ.obj S') hK ⟨e.inv ≫ Θ.map m⟩
  obtain ⟨e₁⟩ := hΘ _ h₁
  let j := Θ.preimageIso (Y := S') e₁
  exact h₂ j.hom.1.map hD' j.hom.2 hψ hr N hN

end ClassicalLanglands.LocalSystemPoint
