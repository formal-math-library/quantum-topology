import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SimpleFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothFamily

/-!
# Charts with connection through simple torsors

A torsor with connection whose adjoint bundle has only central sections is a member of a family with
connection over a smooth domain which lifts along square-zero thickenings.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_chart_carries`
-/

noncomputable section

universe u

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive)
open LanglandsSpectral (chartFamilies ChartFamily)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {E : C.CoordinateFields}

/-- **A chart with connection through a simple torsor.** -/
theorem exists_chart_carries [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hE : E.IsDual) {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {T₀ : TwoChartTorsor H C k}
    (D₀ : T₀.Connection E)
    (s₀ : finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k H))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (F : TwoChartTorsor H C S) (D : F.Connection E) (z : S →ₐ[k] k) (h : Hom z F T₀),
      (chartFamilies H C).HasInfinitesimalLifting (⟨.of k S, F⟩ : ChartFamily H C) ∧
        h.Carries D D₀ := by
  have := hH.1
  obtain ⟨B, _, _, z, U, _, hU, ⟨h⟩⟩ :=
    SatakeTheory.CoarseFunctor.exists_smooth_hasInfinitesimalLifting hH T₀
  -- restrict the family to a domain
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum B, p.asIdeal = RingHom.ker z :=
    ⟨⟨_, RingHom.ker_isPrime z⟩, rfl⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k p
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p.asIdeal)
  obtain ⟨g, hg, hdom⟩ := DerivedGeometry.exists_away_isDomain p.asIdeal
  have := hdom (Localization.Away g)
  have : Algebra.Smooth B (Localization.Away g) := .of_isLocalization_Away g
  have : Algebra.Smooth k (Localization.Away g) := .comp k B _
  obtain ⟨z₁, U₁, -, hU₁, ⟨h₁⟩⟩ := SatakeTheory.CoarseFunctor.exists_away h hU
    (isUnit_iff_ne_zero.2 fun h ↦ hg (hp ▸ h))
  -- restrict it to the part where the central sections span the cohomology
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨ρ, hρ⟩ := TwoChartCurve.CoordinateFields.exists_isResidue hE
  obtain ⟨a, ha⟩ : ∃ a, ρ a = 1 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hρ.ne_zero
    exact ⟨(ρ a)⁻¹ • a, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha]⟩
  have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) :=
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb).transpose_antipode
  obtain ⟨v, ζ, hv, hζ, hd⟩ := hH.exists_centralFrame hb
  obtain ⟨s, hx, hs⟩ := h₁.exists_forall_smul_mem_range hζ (a := a) hc
    (surjective_coprod_centralMap hζ hd hH hb hE hρ ha hv s₀)
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hx (by rw [h, map_zero]))
  have : Algebra.Smooth k (Localization.Away s) := .comp k (Localization.Away g) _
  let z₂ : Localization.Away s →ₐ[k] k := IsLocalization.liftAlgHom (M := .powers s) (f := z₁)
    fun ⟨_, n, hn⟩ ↦ by
      subst hn
      rw [map_pow]
      exact (isUnit_iff_ne_zero.2 hx).pow n
  obtain ⟨U₂, ⟨i⟩⟩ := U₁.exists_hom (IsScalarTower.toAlgHom k _ (Localization.Away s))
  obtain ⟨h₂, -⟩ := i.existsUnique_factor (χ := z₂) (fun r ↦ by
    simp [z₂, IsLocalization.liftAlgHom_apply]) h₁
  let i' : (⟨.of k (Localization.Away g), U₁⟩ : ChartFamily H C) ⟶
      ⟨.of k (Localization.Away s), U₂⟩ :=
    ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Localization.Away g) (Localization.Away s)), i⟩
  have hU₂ : (chartFamilies H C).HasInfinitesimalLifting
      (⟨.of k (Localization.Away s), U₂⟩ : ChartFamily H C) :=
    DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.away (X := chartFamilies H C) hU₁ i' s
      (CategoryTheory.Iso.refl (CommAlgCat.of k (Localization.Away s))) rfl
  have hs' := i.surjective_coprod_of_isUnit hζ hc hs (IsLocalization.Away.algebraMap_isUnit s)
  -- correct a connection at the point
  obtain ⟨D⟩ := nonempty_connection hb hμ hρ hζ hv hd ha hs' h₂ D₀
  obtain ⟨E₀, hE₀⟩ := h₂.exists_carries D
  obtain ⟨w₀, hw₀, e₀, e₁⟩ := E₀.exists_eq_add hb D₀
  obtain ⟨w, hw, rfl⟩ := h₂.exists_mapPair_eq (fun a ↦ ⟨algebraMap k _ a, by simp⟩) hc hs'
    (fun x w h ↦ eq_zero_of_scaledCech_add_eq_zero hζ hd hρ ha hv h) hw₀
  obtain ⟨D', hD₀, hD₁⟩ := D.exists_add hb hw
  refine ⟨_, _, ‹_›, _, ‹_›, U₂, D', z₂, h₂, hU₂, ?_, ?_⟩
  · rw [hD₀, e₀]
    exact (h₂.hom₀.isRestriction_one_add_row_iff hb E₀.isConnection₀ hE₀.isRestriction₀ _ _).2 rfl
  · rw [hD₁, e₁]
    exact (h₂.hom₁.isRestriction_one_add_row_iff hb E₀.isConnection₁ hE₀.isRestriction₁ _ _).2 rfl

end ClassicalLanglands.BunG.TwoChartTorsor
