/-
Nilpotent sections of the adjoint bundle at the generic point.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.HorizontalSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentRow
import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields

/-!
# Nilpotent sections at the generic point

A section of the adjoint bundle of a torsor on a curve is nilpotent if it is nilpotent at the
generic point. So if a torsor without nilpotent Higgs fields has a connection, in genus at least
two, then the only subspace of its generic adjoint fibre that is stable under the connection and
consists of nilpotent sections is zero.

## Main results

* `HopfAlgebra.AffineTorsor.IsNilpotentRow.of_mapRows`
* `ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs.eq_zero_of_mapRows`
* `ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs.eq_bot_of_connection`
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (rowsDerivative)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- **A section is nilpotent** if its image under an injective map of torsors is. -/
theorem HopfAlgebra.AffineTorsor.IsNilpotentRow.of_mapRows {k H B B' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {φ : B →ₐ[k] B'}
    {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} (g : AffineTorsor.Hom φ P P')
    (hφ : Function.Injective φ) {v : P.rows fun i l ↦ antipode k (d l i)}
    (hv : P'.IsNilpotentRow hb (g.mapRows v)) : P.IsNilpotentRow hb v := fun a ↦ by
  obtain ⟨N, hN⟩ := hv (g.toAlgHom a)
  refine ⟨N, g.injective hφ ?_⟩
  have h (N : ℕ) : g.toAlgHom ((P.rowDerivation hb v)^[N] a) =
      (P'.rowDerivation hb (g.mapRows v))^[N] (g.toAlgHom a) := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', g.apply_rowDerivation, ih]
  rw [h, hN, map_zero]

namespace ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
  {C : TwoChartCurve k} {E : C.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {ψ : K ⊗[k] C.A →ₐ[K] F}
  {T : TwoChartTorsor H C K} (hT : T.HasNoNilpotentHiggs E hb)
  (hψ : TwoChartCurve.IsFunctionField ψ)

include hT hψ

/-- A Higgs field that is nilpotent at the generic point is zero. -/
theorem eq_zero_of_mapRows {v : T.P₀.rows (fun i l ↦ antipode k (d l i)) × T.P₁.rows _}
    (hv : T.scaledCech _ E.g v = 0)
    (h : (T.generic ψ).IsNilpotentRow hb ((T.genericHom₁ ψ).mapRows v.2)) : v = 0 :=
  hT v hv (.of_mapRows (T.genericHom₁ ψ) (hψ.injective.comp (C.res₁_injective K)) h)

/-- **No nilpotent horizontal subspaces** at the generic point. -/
theorem eq_bot_of_connection [IsAlgClosed k] [CharZero k] [IsAlgClosed K]
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) {A : T.Connection E} {δ : Derivation k F F}
    {D : Derivation k (T.generic ψ).A (T.generic ψ).A} (hD : (T.generic ψ).IsConnectionOver δ D)
    (h : (T.genericHom ψ).IsRestriction 1 A.conn D)
    {N : Submodule F ((T.generic ψ).rows fun i l ↦ antipode k (d l i))}
    (hN : ∀ v ∈ N, (T.generic ψ).IsNilpotentRow hb v ∧ rowsDerivative D hD.isEquivariant v ∈ N) :
    N = ⊥ := by
  by_contra h0
  obtain ⟨v, hv0, hv, hvN⟩ := exists_scaledCech_eq_zero_of_connection hψ hg hE
    (SatakeTheory.CoarseFunctor.isComatrix_antipode_adjoint hb) hD h h0 fun v hv ↦ (hN v hv).2
  exact hv0 (hT.eq_zero_of_mapRows hψ hv (hN _ hvN).1)

end ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs
