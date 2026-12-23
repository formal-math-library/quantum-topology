/-
Smooth charts of the stack of bundles near the bundle of a local system.
-/
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.BundleChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SmoothChart

/-!
# Smooth charts over domains

The bundle of a local system over a field is a member of a family over a smooth domain which is a
smooth chart of the stack of bundles. All classes of its members are Kodaira–Spencer classes.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_isKodairaSpencer_away`: the classes.
* `ClassicalLanglands.LocalSystemPoint.exists_domain_chart`: the chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module TrivSqZeroExt
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace ClassicalLanglands

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}

/-- **Every class is a Kodaira–Spencer class** on a localisation of a chart smooth over the stack
of bundles. -/
theorem BunG.TwoChartTorsor.Hom.exists_isKodairaSpencer_away {S S' R : Type u} [CommRing S]
    [Algebra k S] [CommRing S'] [Algebra k S'] [Algebra S S'] [IsScalarTower k S S'] [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve S} (M : Model T)
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z) (u : M.obj ⟶ z) [IsIso u] (s : S)
    [IsLocalization.Away s S'] {T' : TwoChartTorsor H C.toTwoChartCurve S'}
    (i : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k S S') T T') {f : S' →ₐ[k] R}
    {Q : TwoChartTorsor H C.toTwoChartCurve R} (h : TwoChartTorsor.Hom f T' Q)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (κ : Q.P.rows fun i l ↦ antipode k (d l i)) :
    ∃ w : S' →ₗ[k] R, (∀ r s, w (r * s) = f r * w s + f s * w r) ∧ h.IsKodairaSpencer hb w κ := by
  obtain ⟨D, q, hD⟩ := TwoChartTorsor.exists_deformation hb Q κ
  obtain ⟨g, F, hg, hF⟩ := M.exists_hom_lift hz u (f := fstHom k R R) (fun x ↦ ⟨inl x, rfl⟩)
    ⟨2, kerIdeal_sq R R⟩ (h.comp i) q
  have h1 (r : S) : (g r).fst = f (algebraMap S S' r) := DFunLike.congr_fun hg r
  have hs : IsUnit (g s) := isUnit_iff_isUnit_fst.2
    (h1 s ▸ (IsLocalization.Away.algebraMap_isUnit s).map f)
  let g' : S' →ₐ[k] TrivSqZeroExt R R := IsLocalization.liftAlgHom (M := Submonoid.powers s)
    (f := g) (by rintro ⟨_, m, rfl⟩; simpa using hs.pow m)
  have hg' (r : S) : g' (algebraMap S S' r) = g r := by simp [g', IsLocalization.liftAlgHom_apply]
  obtain ⟨F', hF'⟩ := i.exists_factor (χ := g') (χ' := g) (AlgHom.ext fun r ↦ (hg' r).symm) F
  have h2 : f = (fstHom k R R).comp g' := AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun r ↦
      (h1 r).symm.trans (congrArg fst (hg' r).symm)))
  refine ⟨_, fun a b ↦ ?_, hD h F' (i.maps_eq_of_comp h2 ?_)⟩
  · show (g' (a * b)).snd = f a * (g' b).snd + f b * (g' a).snd
    simp [h2, mul_comm]
  · simp only [TwoChartTorsor.Hom.maps, TwoChartTorsor.Hom.comp, Prod.mk.injEq] at hF hF' ⊢
    simp only [AlgHom.comp_assoc, hF', hF]
    trivial

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

namespace LocalSystemPoint

/-- **The bundle of a local system is in a family over a smooth domain**, a smooth chart of the
stack of bundles in which all classes are those of derivations. -/
theorem exists_domain_chart (hH : HopfAlgebra.IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (hσ : IsField σ.toBunPoint.algebra)
    {Q : TwoChartTorsor H C.toTwoChartCurve σ.toBunPoint.algebra} {q₀ q₁}
    (hQ : IsRealisation σ.toBunPoint.torsor Q q₀ q₁) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (f : R →ₐ[k] σ.toBunPoint.algebra)
      (_ : TwoChartTorsor.Hom f T Q), (∃ M : Model T, Bun.toBase.IsSchematicAt @Smooth M.obj) ∧
      ∀ {L : Type u} [CommRing L] [Algebra k L] {ψ : R →ₐ[k] L}
        {TL : TwoChartTorsor H C.toTwoChartCurve L} (h : TwoChartTorsor.Hom ψ T TL)
        (κ : TL.P.rows fun i l ↦ antipode k (d l i)), ∃ w : R →ₗ[k] L,
          (∀ r s, w (r * s) = ψ r * w s + ψ s * w r) ∧ h.IsKodairaSpencer hb w κ := by
  obtain ⟨R₀, _, _, _, P, hz, hP, -⟩ := LanglandsStatement.exists_bundleChart X hH
  obtain ⟨v⟩ := hP σ hσ
  obtain ⟨T, p₀, p₁, hM⟩ := exists_isRealisation_family C P
  let M : Model T := ⟨P, p₀, p₁, hM⟩
  obtain ⟨f, φ, -⟩ := M.exists_map (⟨_, q₀, q₁, hQ⟩ : Model Q) v
  have := hσ.isDomain
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum R₀, p.asIdeal = RingHom.ker f :=
    ⟨⟨_, RingHom.ker_isPrime f⟩, rfl⟩
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing k R₀
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k p
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p.asIdeal)
  obtain ⟨g, hg, hdom⟩ := DerivedGeometry.exists_away_isDomain p.asIdeal
  have : Algebra.Smooth R₀ (Localization.Away g) := .of_isLocalization_Away g
  obtain ⟨TR, ⟨i⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R₀ (Localization.Away g))
  have hfg : IsUnit (f g) := by
    obtain ⟨y, hy⟩ := hσ.mul_inv_cancel fun h ↦ hg (hp ▸ h)
    exact .of_mul_eq_one _ hy
  obtain ⟨φ', -⟩ := i.exists_factor (χ := IsLocalization.liftAlgHom (M := Submonoid.powers g)
    (f := f) (by rintro ⟨_, m, rfl⟩; simpa using hfg.pow m)) (χ' := f)
    (AlgHom.ext fun r ↦ by simp) φ
  obtain ⟨M'⟩ := nonempty_model TR
  have : IsOpenImmersion (Bun.toBase.map (M.map M' i)).left :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away g) g
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hM' := isSchematicAt_of_isOpenImmersion (p := Bun.toBase) (P := @Smooth)
    (fun t ↦ let ⟨c, φ, ψ, h, h'⟩ := hz t; ⟨c, φ, ψ, h, h'.2⟩) (M.map M' i)
  exact ⟨_, _, hdom _, _, .comp k R₀ _, TR, _, φ', ⟨M', hM'⟩,
    fun h κ ↦ TwoChartTorsor.Hom.exists_isKodairaSpencer_away M hz (𝟙 _) g i h hb κ⟩

end LocalSystemPoint

end ClassicalLanglands
