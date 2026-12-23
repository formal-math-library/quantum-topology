/-
The sections of the adjoint bundle of a reduced torsor at general points of a chart, in genus one.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Semicontinuity
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.GenericSections
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive

/-!
# Few sections at general points

Let `H → M` be a surjective map of reductive groups, in terms of functions, so that `M` contains a
centraliser. Let a chart of the stack of `M`-torsors on a curve of genus one have a connection, and
one member whose adjoint bundle has central sections only. Then the adjoint `H`-bundle of the
general member has no other sections, either.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_forall_finrank_sections_le_center`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)
open SatakeTheory.CoarseFunctor

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M] {C : TwoChartCurve k}
  {E : C.CoordinateFields}

/-- **Few sections at general points** of a chart with a connection, in genus one. -/
theorem exists_forall_finrank_sections_le_center [Algebra.FiniteType k M]
    [ConnectedSpace (PrimeSpectrum M)] (hM : IsReductive k M) (hE : E.IsDual)
    (hg : finrank k (C.A ⧸
      (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) = 1)
    {π : H →ₐc[k] M} (hπ : Function.Surjective π) (hc : HopfAlgebra.ContainsCentraliser π) {n m : ℕ}
    {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M}
    (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)
    {S : Type u} [CommRing S] [IsDomain S] [Algebra k S]
    {U : TwoChartTorsor M C S}
    (hU : (chartFamilies M C).HasInfinitesimalLifting (⟨.of k S, U⟩ : ChartFamily M C))
    (D : U.Connection E) {z : S →ₐ[k] k} {U₀ : TwoChartTorsor M C k} (h : Hom z U U₀)
    (s : finrank k (LinearMap.ker (U₀.cechBase (fun i l ↦ antipode k (d' l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M))) :
    ∃ s ≠ 0, ∀ {y : S →ₐ[k] k} {U₁ : TwoChartTorsor M C k}, y s ≠ 0 → Hom y U U₁ →
      finrank k (LinearMap.ker (U₁.cechBase (fun i l ↦ π (antipode k (d l i))) 0)) ≤
        finrank k (LieAlgebra.center k (PointDerivation k M)) := by
  let K := AlgebraicClosure (FractionRing S)
  have hK : Function.Injective (algebraMap S K) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) K]
    exact (algebraMap (FractionRing S) K).injective.comp (IsFractionRing.injective S _)
  have : CharZero (FractionRing S) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing S)).injective
  have : Algebra.FormallyEtale (FractionRing S) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale S (FractionRing S) := .of_isLocalization (nonZeroDivisors S)
  have hS := RingHom.formallySmooth_algebraMap.2 (Algebra.FormallySmooth.comp S (FractionRing S) K)
  obtain ⟨V, ⟨hV⟩⟩ := U.exists_hom (IsScalarTower.toAlgHom k S K)
  obtain ⟨D', -⟩ := hV.exists_carries D
  have hV' : IsSubmersive V := isSubmersive_of_isUnit hS hV
    (isSubmersive_iff_one_mem.1 (isSubmersive_of_hasInfinitesimalLifting hU)) (by simp)
  have hd := (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb)
  have hd' := (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k M) hb')
  obtain ⟨g, hg₀, hle⟩ := exists_forall_finrank_sections_le hd'.transpose_antipode h
  have h1 := finrank_sections_le_of_isSubmersive hM hE hg hπ hc hb hb' hV' D'
    ((hle K _ V hV ((map_ne_zero_iff _ hK).2 fun h0 ↦ hg₀ (by rw [h0, map_zero]))).trans s)
  obtain ⟨g', hg', hle'⟩ := exists_forall_finrank_sections_le
    (LanglandsSpectral.isComatrix_comp π hd.transpose_antipode) hV
  exact ⟨g', fun h0 ↦ hg' (by rw [h0, map_zero]), fun hy h ↦ (hle' k _ _ h hy).trans h1⟩

end ClassicalLanglands.BunG.TwoChartTorsor
