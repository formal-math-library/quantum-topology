import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Family
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.CentralChange
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.ExtendedConnection

/-!
# Bundles isomorphic to a very stable one form a closed set

In a family of bundles with connection over a valuation ring an isomorphism of the generic fibre
with a very stable bundle extends. So in every family of bundles with connection the members that
are isomorphic to a very stable bundle form a closed set.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_hom_of_isVeryStable`
* `ClassicalLanglands.BunG.TwoChartTorsor.isClosed_setOf_nonempty_hom`
-/

noncomputable section

open Module
open HopfAlgebra (PointDerivation adjointCoact)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

/-- A valuation ring with a given centre that contains the kernel of a map to a field. -/
private theorem exists_valuationSubring {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    {q : Ideal R} [q.IsPrime] (hq : RingHom.ker f ≤ q) : ∃ (V : ValuationSubring K) (g : R →+* V),
      V.subtype.comp g = f ∧ (IsLocalRing.maximalIdeal V).comap g = q := by
  have h (y : q.primeCompl) : IsUnit (f y) := isUnit_iff_ne_zero.2 fun h ↦ y.2 (hq h)
  obtain ⟨V, hV, _⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime q) h)
  refine ⟨V, ((IsLocalization.lift h).codRestrict V.toSubring hV).comp
    (algebraMap R (Localization.AtPrime q)), RingHom.ext fun x ↦ IsLocalization.lift_eq h x, ?_⟩
  exact (Ideal.comap_comap _ _).symm.trans ((congrArg _ (IsLocalRing.maximalIdeal_comap _)).trans
    (IsLocalization.AtPrime.under_maximalIdeal _ q))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k}

/-- The members of a family that are isomorphic to a bundle are the image of a scheme. -/
private theorem exists_range_comap_eq {R : Type u} [CommRing R] [Algebra k R]
    (T₀ : TwoChartTorsor H C k) (T : TwoChartTorsor H C R) :
    ∃ (W : Type u) (_ : CommRing W) (ι : R →+* W), Set.range (PrimeSpectrum.comap ι) =
      {p : PrimeSpectrum R | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (x : R →ₐ[k] L)
        (TL : TwoChartTorsor H C L), RingHom.ker x = p.asIdeal ∧ Nonempty (Hom x T TL) ∧
          Nonempty (Hom (Algebra.ofId k L) T₀ TL)} := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 inferInstance
  obtain ⟨TR, ⟨i⟩⟩ := T₀.exists_hom (Algebra.ofId k R)
  obtain ⟨W, _, _, ι, U, u, v, -, hU⟩ := T.exists_isom TR
  refine ⟨W, inferInstance, ι, Set.ext fun p ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨TL, ⟨j⟩⟩ := U.exists_hom (IsScalarTower.toAlgHom k W q.asIdeal.ResidueField)
    exact ⟨_, _, _, _, TL, (RingHom.comap_ker _ _).symm.trans
      (congrArg (Ideal.comap ι) (Ideal.ker_algebraMap_residueField _)), ⟨j.comp u⟩,
        ⟨((j.comp v).comp i).copy (Subsingleton.elim _ _)⟩⟩
  · rintro ⟨L, _, _, x, TL, hx, ⟨h⟩, ⟨h₀⟩⟩
    obtain ⟨h', -⟩ := i.exists_factor (χ := x) (Subsingleton.elim _ _) h₀
    obtain ⟨g, ⟨hg, -⟩, -⟩ := hU L x TL h h'
    exact ⟨⟨RingHom.ker g, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (by rw [← hx, ← hg]; rfl)⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {E : C.CoordinateFields}
  {n : ℕ} {T₀ : TwoChartTorsor H C k} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} (hH : HopfAlgebra.IsReductive k H)
  (hg : 2 ≤ finrank k
    (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
  (hE : E.IsDual) (hT₀ : T₀.IsVeryStable E hb)

include hH hg hE hT₀

/-- **Isomorphisms with a very stable bundle extend over valuation rings**, for bundles with
connection. -/
theorem nonempty_hom_of_isVeryStable {V K : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Algebra k V] [Field K] [IsAlgClosed K] [Algebra V K] [IsFractionRing V K] [Algebra k K]
    [IsScalarTower k V K] {T : TwoChartTorsor H C V} {TK : TwoChartTorsor H C K}
    (w : Hom (IsScalarTower.toAlgHom k V K) T TK) (A₀ : T₀.Connection E) (A : T.Connection E)
    (u₀ : Hom (Algebra.ofId k K) T₀ TK) : Nonempty (Hom (Algebra.ofId k V) T₀ T) := by
  obtain ⟨TV, ⟨i⟩⟩ := T₀.exists_hom (Algebra.ofId k V)
  obtain ⟨u, -⟩ := i.exists_factor (χ := IsScalarTower.toAlgHom k V K) (Subsingleton.elim _ _) u₀
  obtain ⟨u, -, hu⟩ := exists_range_mapRows_subset (E := E) hH u w
  obtain ⟨AK, hw⟩ := w.exists_carries A
  obtain ⟨AV, hV⟩ := exists_carries_of_isVeryStable hH hg hE hT₀ i u w hu A₀ hw
  obtain ⟨h, -⟩ := exists_hom_of_carries hH hg hE hT₀ i u w hu hV hw
  exact ⟨(h.comp i).copy (Subsingleton.elim _ _)⟩

/-- **The bundles isomorphic to a very stable one form a closed set** in families of bundles with
connection. -/
theorem isClosed_setOf_nonempty_hom (A₀ : T₀.Connection E) {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} (A : T.Connection E) :
    IsClosed {p : PrimeSpectrum R | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (x : R →ₐ[k] L)
      (TL : TwoChartTorsor H C L), RingHom.ker x = p.asIdeal ∧ Nonempty (Hom x T TL) ∧
        Nonempty (Hom (Algebra.ofId k L) T₀ TL)} := by
  obtain ⟨W, _, ι, hι⟩ := exists_range_comap_eq T₀ T
  refine hι ▸ PrimeSpectrum.isClosed_range_of_stableUnderSpecialization ι (hι ▸ ?_)
  rintro p q hpq ⟨L, _, _, x, TL, hx, ⟨h⟩, ⟨h₀⟩⟩
  let K := AlgebraicClosure L
  obtain ⟨TK, ⟨j⟩⟩ := TL.exists_hom (IsScalarTower.toAlgHom k L K)
  obtain ⟨V, g, hg₁, hg₂⟩ := exists_valuationSubring ((algebraMap L K).comp x.toRingHom)
    (q := q.asIdeal) <| (RingHom.ker_comp_of_injective _ (algebraMap L K).injective).le.trans
      (hx.le.trans ((PrimeSpectrum.le_iff_specializes p q).2 hpq))
  let _ : Algebra k V := (g.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k V K := .of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply k L K c).trans ((congrArg _ (x.commutes c)).symm.trans
      (RingHom.congr_fun hg₁ (algebraMap k R c)).symm)
  let y : R →ₐ[k] V := { g with commutes' := fun _ ↦ rfl }
  obtain ⟨TV, ⟨a⟩⟩ := T.exists_hom y
  obtain ⟨AV, -⟩ := a.exists_carries A
  obtain ⟨w, -⟩ := a.exists_factor (χ := IsScalarTower.toAlgHom k V K)
    (χ' := (IsScalarTower.toAlgHom k L K).comp x)
      (AlgHom.ext fun r ↦ (RingHom.congr_fun hg₁ r).symm) (j.comp h)
  obtain ⟨e⟩ := nonempty_hom_of_isVeryStable hH hg hE hT₀ w A₀ AV
    ((j.comp h₀).copy (Subsingleton.elim _ _))
  obtain ⟨T', ⟨r⟩⟩ := TV.exists_hom (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V))
  exact ⟨_, _, _, _, T', (RingHom.comap_ker _ _).symm.trans
    ((congrArg (Ideal.comap g) IsLocalRing.ker_residue).trans hg₂), ⟨r.comp a⟩,
      ⟨(r.comp e).copy (Subsingleton.elim _ _)⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
