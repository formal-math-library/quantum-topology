/-
Families of bundles with connection with a very stable member.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SmoothFamily
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.Openness
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.Versal

/-!
# Families of bundles with connection that have a very stable member

Every bundle with connection on two charts whose bundle comes from a smooth chart of the stack of
bundles lies in a family over a smooth domain that has a very stable member over the ground field,
with no infinitesimal automorphisms but the central ones. The generic member of a large family is
versal, so it has no nilpotent Higgs fields, and this is an open condition.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_smooth_family_isVeryStable`: **the family**.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {n : ℕ} {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}
  [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {E : C.CoordinateFields}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

/-- **Every bundle with connection is in a smooth family with a very stable member**, if its bundle
is in a family over a smooth domain in which all classes are those of derivations. -/
theorem exists_smooth_family_isVeryStable {R L : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.Smooth k R] [Field L] [IsAlgClosed L] [Algebra k L] {T : TwoChartTorsor H C R}
    {Q : TwoChartTorsor H C L} {ρ : C.A →ₗ[k] k} (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hT : ∀ {L : Type u} [Field L] [Algebra k L] {ψ : R →ₐ[k] L} {TL : TwoChartTorsor H C L}
      (h : Hom ψ T TL) (κ : TL.P.rows fun i l ↦ antipode k (d l i)), ∃ w : R →ₗ[k] L,
        (∀ r s, w (r * s) = ψ r * w s + ψ s * w r) ∧ h.IsKodairaSpencer hb w κ)
    (hE : E.IsDual) (hρ : E.IsResidue ρ) {φ : R →ₐ[k] L} (h : Hom φ T Q) (A : Q.Connection E) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (TS : TwoChartTorsor H C S) (AS : TS.Connection E) (x : S →ₐ[k] L) (hx : Hom x TS Q)
      (y : S →ₐ[k] k) (T₀ : TwoChartTorsor H C k) (A₀ : T₀.Connection E) (hy : Hom y TS T₀),
      hx.Carries AS A ∧ hy.Carries AS A₀ ∧ (∃ z : R →ₐ[k] k, Nonempty (Hom z T T₀)) ∧
        finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) =
          finrank k (LieAlgebra.center k (PointDerivation k H)) ∧ T₀.IsVeryStable E hb := by
  obtain ⟨B, _, _, _, _, ψ, TB, hTB, AB, x, hx, hA, K, _, _, _, θ, TK, hK, hθ, h₁, h₂⟩ :=
    exists_versal_family_of_connection hH hg hb hT hE hρ h A
  have hd := FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb
  obtain ⟨g, hg₀, hle⟩ := exists_forall_finrank_sections_le hd.transpose_antipode hK
  obtain ⟨g', hg', hs⟩ := exists_forall_hasNoNilpotentHiggs hθ hK
    (hasNoNilpotentHiggs_of_span_eq_top hH hE (top_unique fun κ _ ↦ Submodule.subset_span (h₂ κ)))
  obtain ⟨S, _, _, _, _, TS, AS, x, hx, y, T₀, A₀, hy, hA, hA₀, z, h₀, hz⟩ :=
    hA.exists_smooth_family (mul_ne_zero (ne_zero_of_map hg₀) hg')
  rw [map_mul] at hz
  refine ⟨S, _, ‹_›, _, ‹_›, TS, AS, x, hx, y, T₀, A₀, hy, hA, hA₀, ⟨_, ⟨h₀.comp hTB⟩⟩,
    le_antisymm ((hle k z T₀ h₀ (left_ne_zero_of_mul hz)).trans_eq h₁)
      (T₀.finrank_center_le_finrank_sections hb), fun hL ↦ hs ?_ (hL.comp h₀)⟩
  exact (map_ne_zero (Algebra.ofId k _)).2 (right_ne_zero_of_mul hz)

end ClassicalLanglands.BunG.TwoChartTorsor
