/-
Torsors without nilpotent Higgs fields.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Very stable torsors

A section of the adjoint bundle of a torsor is nilpotent if its vertical derivation is locally
nilpotent. A torsor on a two-chart curve is very stable if no extension of the ground field gives it
a nilpotent section of the adjoint bundle with values in the differentials, other than zero.

## Main definitions

* `HopfAlgebra.AffineTorsor.IsNilpotentRow`: nilpotent sections of the adjoint bundle.
* `ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs`: there are none with values in the
  differentials.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsVeryStable`: not over larger fields either.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}

/-- A section of the adjoint bundle is *nilpotent* if its derivation is locally nilpotent. -/
def HopfAlgebra.AffineTorsor.IsNilpotentRow {B : Type u} [CommRing B] [Algebra k B]
    (P : AffineTorsor k H B) (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (v : P.rows fun i l ↦ antipode k (d l i)) : Prop :=
  ∀ a : P.A, ∃ N : ℕ, (P.rowDerivation hb v)^[N] a = 0

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {C : TwoChartCurve k} (E : C.CoordinateFields)
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- A family of torsors has *no nilpotent Higgs fields*: a section of the adjoint bundle with values
in the differentials whose values are nilpotent is zero. -/
def HasNoNilpotentHiggs {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R) : Prop :=
  ∀ v, T.scaledCech (fun i l ↦ antipode k (d l i)) E.g v = 0 → T.P₁.IsNilpotentRow hb v.2 → v = 0

/-- A torsor over the ground field is *very stable* if it has no nilpotent Higgs fields over any
extension of the ground field. -/
def IsVeryStable (T : TwoChartTorsor H C k) : Prop :=
  ∀ {L : Type u} [Field L] [Algebra k L] {TL : TwoChartTorsor H C L}
    (_ : Hom (Algebra.ofId k L) T TL), TL.HasNoNilpotentHiggs E hb

end ClassicalLanglands.BunG.TwoChartTorsor
