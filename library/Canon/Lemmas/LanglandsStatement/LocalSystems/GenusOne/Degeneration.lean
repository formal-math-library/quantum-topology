import Canon.Lemmas.AffineGroup.AdjointMatrix
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.Contraction
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.Eigenvector
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.GlobalField
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.JoinedReductions
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.PicardVessiot
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.Reduction

/-!
# Degeneration of bundles with connection on a curve of genus one

A bundle with connection is reduced to its differential Galois group. If a reductive subgroup that
contains the Galois group has sections of the adjoint bundle which are not central, then the Galois
group has an eigenvector in its Lie algebra, and a cocharacter contracts the Galois group into a
smaller subgroup. So in the end there are only central sections.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_simple_reduction`
-/

noncomputable section

open HopfAlgebra Module Polynomial TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong exists_familyAlong_carries)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- **Every bundle with connection on a curve of genus one is joined to one from a subgroup** that
contains the centraliser of its centre, and there the adjoint bundle has only central sections. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_simple_reduction {k H : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {C : TwoChartCurve k}
    {E : C.CoordinateFields} (hE : E.IsDual) (hg : finrank k (C.A ⧸
      (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) = 1)
    {T : TwoChartTorsor H C k} (D : T.Connection E) :
    ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (_ : Algebra.FiniteType k L)
      (_ : ConnectedSpace (PrimeSpectrum L)) (π : H →ₐc[k] L) (T' : TwoChartTorsor H C k)
      (D' : T'.Connection E) (V : TwoChartTorsor L C k) (DV : V.Connection E)
      (s : FamilyAlong π T' V) (m : ℕ) (b : Basis (Fin m) k (PointDerivation k L))
      (d : Fin m → Fin m → L), IsReductive k L ∧ Function.Surjective π ∧
        ContainsCentraliser π ∧ s.Carries D' DV ∧
        (∀ j, adjointCoact k L (b j) = ∑ i, b i ⊗ₜ d i j) ∧
        finrank k (LinearMap.ker (V.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
          finrank k (LieAlgebra.center k (PointDerivation k L)) ∧
        Relation.ReflTransGen (fun a b : Σ T : TwoChartTorsor H C k, T.Connection E ↦
          a.2.IsJoined b.2) ⟨T, D⟩ ⟨T', D'⟩ := by
  obtain ⟨u₀, u₁, hu⟩ := exists_globalField hE hg
  obtain ⟨A, _, _, ρ₀, U, DU, r₀, hρ, hr₀, hU⟩ := D.exists_isSimple_reduction hE
  have : Algebra.FiniteType k A := .of_surjective (ρ₀ : H →ₐ[k] A) hρ
  obtain ⟨M, _, _, _, _, π, ρ, r, hM, hπ, hc, hr⟩ : ∃ (M : Type u) (_ : CommRing M)
      (_ : HopfAlgebra k M) (_ : Algebra.FiniteType k M) (_ : ConnectedSpace (PrimeSpectrum M))
      (π : H →ₐc[k] M) (ρ : M →ₐc[k] A) (r : FamilyAlong (ρ.comp π) T U), IsReductive k M ∧
        Function.Surjective π ∧ ContainsCentraliser π ∧ r.Carries D DU :=
    ⟨H, _, _, ‹_›, ‹_›, .id k H, ρ₀, r₀, hH, Function.surjective_id, containsCentraliser_id, hr₀⟩
  clear hr₀ r₀
  induction hN : finrank k (PointDerivation k M) using Nat.strong_induction_on generalizing M T with
  | _ N ih
  obtain ⟨V, DV, s, hs⟩ := exists_familyAlong_carries ρ DU
  obtain ⟨m, b, d, hb⟩ := exists_adjoint_matrix k M
  by_cases h : finrank k (LinearMap.ker (V.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M))
  · obtain ⟨T', D', r', hr'⟩ := exists_familyAlong_carries π DV
    exact ⟨M, _, _, ‹_›, ‹_›, π, T', D', V, DV, r', m, b, d, hM, hπ, hc, hr', hb, h,
      .single (isJoined_of_homFamily (HomFamily.const (ρ.comp π) k[X]) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) hr (hr'.trans hs))⟩
  have hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) := by
    rw [← SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb]
    exact (FDComod.isComatrix_coeff (adjointComodule k M) b).transpose_antipode
  rw [not_le, s.finrank_sections_eq hd] at h
  obtain ⟨e, he, χ, hχ, h⟩ := exists_eigenvector hM hu hU ρ hb h
  obtain ⟨L, _, _, π', ρ', φ, hπ', hL, _, hc', hlt, hφ₁, hφ₀⟩ := exists_contraction hM ρ he hχ h
  have : Algebra.FiniteType k L := .of_surjective (π' : M →ₐ[k] L) hπ'
  obtain ⟨T₁, D₁, r₁, hr₁⟩ := exists_familyAlong_carries (ρ'.comp (π'.comp π)) DU
  obtain ⟨S, _, _, _, _, TS, DS, x, y, hx, hy, h₀, h₁⟩ := isJoined_of_homFamily
    ⟨fun δ ↦ (pointsComap π _).comp (φ.hom δ), fun f δ g ↦
      congrArg (pointsComap π _) (φ.pointsMap_hom f δ g)⟩
    (fun δ g hδ ↦ congrArg (pointsComap π _) (hφ₀ δ g hδ))
    (fun δ g hδ ↦ congrArg (pointsComap π _) (hφ₁ δ g hδ)) hr₁ hr
  obtain ⟨L', _, _, _, _, π₁, T', D', V', DV', s', m', b', d', h₁', h₂', h₃', h₄', h₅', h₆', h₇'⟩ :=
    ih _ (hN ▸ hlt) D₁ L _ _ ‹_› ‹_› (π'.comp π) ρ' r₁ hL (hπ'.comp hπ) (hc.comp hπ hπ' hc') hr₁ rfl
  exact ⟨L', _, _, ‹_›, ‹_›, π₁, T', D', V', DV', s', m', b', d', h₁', h₂', h₃', h₄', h₅', h₆',
    .head ⟨S, _, ‹_›, _, ‹_›, TS, DS, y, x, hy, hx, h₁, h₀⟩ h₇'⟩
