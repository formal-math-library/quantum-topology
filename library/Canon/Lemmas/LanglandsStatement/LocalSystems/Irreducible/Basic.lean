/-
Bundles with connection without horizontal nilpotent subspaces.
-/
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.Basic
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowLattice

/-!
# Irreducible bundles with connection

A horizontal reduction of a bundle with connection to a parabolic subgroup gives a horizontal
subspace of the adjoint bundle, at the generic point, that consists of nilpotent elements that
commute: the centre of the nilradical. A family is called irreducible if its members over
algebraically closed fields have no such subspace but zero.

## Main definition

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.IsIrreducible`
-/

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (rowsDerivative)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k} {E : C.CoordinateFields}
  {T : TwoChartTorsor H C R} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}

/-- A family with connection is *irreducible* if the generic fibre of the adjoint bundle of each of
its members has no horizontal subspace of commuting nilpotent elements, other than zero. -/
def Connection.IsIrreducible (A : T.Connection E)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) : Prop :=
  ∀ {K F : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F] {x : R →ₐ[k] K} {T' : TwoChartTorsor H C K} (s : Hom x T T')
    {A' : T'.Connection E} {ψ : K ⊗[k] C.A →ₐ[K] F} {δ : Derivation k F F}
    {D : Derivation k (T'.generic ψ).A (T'.generic ψ).A} (hD : (T'.generic ψ).IsConnectionOver δ D),
    s.Carries A A' → TwoChartCurve.IsFunctionField ψ → (T'.genericHom ψ).IsRestriction 1 A'.conn D →
      ∀ N : Submodule F ((T'.generic ψ).rows fun i l ↦ antipode k (d l i)),
        (∀ v ∈ N, (T'.generic ψ).IsNilpotentRow hb v ∧ rowsDerivative D hD.isEquivariant v ∈ N ∧
          ∀ w ∈ N, ∀ j, (T'.generic ψ).rowDerivation hb v ((w : Fin n → (T'.generic ψ).A) j) = 0) →
            N = ⊥

/-- Irreducible families give irreducible families. -/
theorem Connection.IsIrreducible.of_carries {R' : Type u} [CommRing R'] [Algebra k R']
    {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} {h : Hom f T T'} {A : T.Connection E}
    {A' : T'.Connection E} {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
    (hA : A.IsIrreducible hb) (hh : h.Carries A A') : A'.IsIrreducible hb :=
  fun s _ _ _ _ hD hs hψ hr N hN ↦ hA (s.comp h) hD (hs.comp hh) hψ hr N hN

end ClassicalLanglands.BunG.TwoChartTorsor
