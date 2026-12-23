/-
Sections over semistable families of bundles extend to families over normal domains.
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.OpenCover
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.Extension
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Canon.Lemmas.FurtherProofs.BundleQuotient.ValuativeSections
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Sections over semistable families extend to families over normal domains

A section of a line bundle over the semistable families of bundles that extends over valuation rings
extends to the families over integrally closed domains whose generic member is semistable: the
domain is the intersection of the valuation rings that contain it.

## Main results

* `BundleQuotient.restrictSection_eq_of_openCover`: extensions may be tested on open parts.
* `BundleQuotient.extendsTo_of_isIntegrallyClosed`: families over integrally closed domains.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open Scheme.Modules hiding pullback

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R'']

open Setting.FrameGenerators

/-- A family over the target of a composite of two maps of rings is one over the algebra between. -/
theorem exists_model_comp {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    {T'' : TwoChartTorsor H C.toTwoChartCurve R''} (M'' : Model T'') {f : R →ₐ[k] R''}
    (h : TwoChartTorsor.Hom f T T'') (g : R →ₐ[k] R') (g' : R' →ₐ[k] R'') (hg : g'.comp g = f) :
    ∃ (T' : TwoChartTorsor H C.toTwoChartCurve R') (M' : Model T') (u : TwoChartTorsor.Hom g T T')
      (u' : TwoChartTorsor.Hom g' T' T''), M'.map M'' u' ≫ M.map M' u = M.map M'' h := by
  obtain ⟨T', ⟨u⟩⟩ := T.exists_hom g
  obtain ⟨M'⟩ := BunG.nonempty_model T'
  have hc : algHomEquivSpec g' ≫ algHomEquivSpec g = algHomEquivSpec f := by
    rw [← algHomEquivSpec_comp, hg]
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase)
    (M.map M' u) (M.map M'' h) (algHomEquivSpec g') hc
  obtain ⟨f', u', rfl⟩ := M'.exists_map M'' v
  obtain rfl : f' = g' := algHomEquivSpec.injective hv
  exact ⟨T', M', u, u', hv'⟩

variable {B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}

variable [CharZero k]
  {s : ∀ z,
    Γ((B.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
  (hB : B.IsLineBundle) (hs : s ∈ (B.pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections)

include hB hs

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A section extends `s` to a family if it does on open parts that meet all semistable members. -/
theorem restrictSection_eq_of_openCover
    {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} {t : Γ(B.obj y, ⊤)}
    (h : ∀ (z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
      (f : z.obj ⟶ y) (q : z.obj.base.left), ∃ (x : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
        (m : x ⟶ y), IsOpenImmersion m.base.left ∧ f.base.left q ∈ Set.range m.base.left ∧
          ∀ (w : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
            (g : w.obj ⟶ x), restrictSection B (g ≫ m) t = s w)
    (z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
    (f : z.obj ⟶ y) :
    restrictSection B f t = s z := by
  refine StackModule.eq_of_openCover fun q ↦ ?_
  obtain ⟨x, m, hm, hq, hx⟩ := h z f q
  have : IsOpenImmersion (Bun.toBase.map m).left := hm
  obtain ⟨w, l, -, hl, hql, hlU⟩ := exists_isAffine_mem (p := Bun.toBase) z.obj (s := q)
    (U := f.base.left ⁻¹ᵁ m.base.left.opensRange) hq
  obtain ⟨n, hn⟩ := Functor.exists_lift_of_range_subset (p := Bun.toBase) m (l ≫ f) (by
    rintro _ ⟨r, rfl⟩
    exact hlU ⟨r, rfl⟩)
  refine ⟨w, l, hl, hql, ?_⟩
  rw [← restrictSection_comp _ hB, ← hn]
  exact (hx ⟨w, .of_hom l z.property⟩ n).trans
    (StackModule.restrictSection_of_mem_sections hs (z := ⟨w, .of_hom l z.property⟩) l).symm

variable (hO : ExtendsOverValuationRings C s) {D : Setting C.toTwoChartCurve H}
  (hD : D.DetectsSemistable)

include hO hD

/-- **Sections extend to families over integrally closed domains.** -/
theorem extendsTo_of_isIntegrallyClosed {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra k R] [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    [IsFractionRing R K] {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    {e : Γ(B.obj M.obj, ⊤)} (he : Scheme.Modules.IsGenerator _ e)
    {T' : TwoChartTorsor H C.toTwoChartCurve K} (M' : Model T')
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R K) T T')
    (hM' : Bun.HasSemistableAdjoint M'.obj) :
    ExtendsTo s M.obj := by
  have he' := isGenerator_restrictSection hB (M.map M' h) he
  obtain ⟨a, ha, hau⟩ := Setting.existsUnique_eq_baseFunction_smul M' he' (s ⟨M'.obj, hM'⟩)
  -- the factor lies in every valuation ring
  obtain ⟨r, rfl⟩ : ∃ r, algebraMap R K r = a := by
    rw [← IsIntegrallyClosed.isIntegral_iff (R := R)]
    by_contra hr
    obtain ⟨V, hV, haV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure R K).toSubring) hr
    let ψ : R →+* V := (algebraMap R K).codRestrict V.toSubring fun r ↦ hV isIntegral_algebraMap
    let : Algebra k V := (ψ.comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k V K := .of_algebraMap_eq fun c ↦ IsScalarTower.algebraMap_apply k R K c
    let g : R →ₐ[k] V := { ψ with commutes' := fun _ ↦ rfl }
    obtain ⟨T₁, M₁, u, u', huu⟩ := exists_model_comp M M' h g (IsScalarTower.toAlgHom k V K)
      (AlgHom.ext fun _ ↦ rfl)
    obtain ⟨t, ht⟩ := hO M₁ M' u' hM'
    obtain ⟨b, hb, -⟩ := Setting.existsUnique_eq_baseFunction_smul M₁
      (isGenerator_restrictSection hB (M.map M₁ u) he) t
    rw [← hb, Setting.restrictSection_baseFunction_smul, ← restrictSection_comp _ hB, huu] at ht
    exact haV (hau _ ht ▸ b.2)
  have hR : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨U, hU⟩ := Setting.exists_opens hD M.obj
  refine ⟨baseFunction M r • e, restrictSection_eq_of_openCover hB hs fun z f q ↦ ?_, fun t ht ↦ ?_⟩
  · -- on the basic open sets of semistable members
    have hq : f.base.left q ∈ U := ((hU f).1 z.property).ge trivial
    obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq U.isOpen
    have hg : algebraMap R K g ≠ 0 := fun h0 ↦ by
      have hqg : f.base.left q ∈ PrimeSpectrum.basicOpen g := hqg
      rw [(injective_iff_map_eq_zero _).1 hR g h0, PrimeSpectrum.basicOpen_zero] at hqg
      exact hqg
    let χ : Localization.Away g →ₐ[k] K := IsLocalization.liftAlgHom (M := Submonoid.powers g)
      (f := IsScalarTower.toAlgHom k R K) fun y ↦ by
        obtain ⟨i, hi⟩ := y.2
        rw [← hi, map_pow]
        exact (isUnit_iff_ne_zero.2 hg).pow i
    have hχ : χ.comp (IsScalarTower.toAlgHom k R (Localization.Away g)) =
        IsScalarTower.toAlgHom k R K := AlgHom.ext fun r ↦ by simp [χ]
    obtain ⟨T₁, M₁, u, u', huu⟩ := exists_model_comp M M' h _ χ hχ
    have hr : Set.range (M.map M₁ u).base.left = (PrimeSpectrum.basicOpen g).1 :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
    have hM₁ : Bun.HasSemistableAdjoint M₁.obj := (hU (M.map M₁ u)).2 <|
      top_unique fun t _ ↦ hgU (hr.le ⟨t, rfl⟩)
    have key : restrictSection B (M.map M₁ u) (baseFunction M r • e) = s ⟨M₁.obj, hM₁⟩ := by
      obtain ⟨c, hc, -⟩ := Setting.existsUnique_eq_baseFunction_smul M₁
        (isGenerator_restrictSection hB (M.map M₁ u) he) (s ⟨M₁.obj, hM₁⟩)
      have h1 := StackModule.restrictSection_of_mem_sections hs (y := ⟨M₁.obj, hM₁⟩)
        (z := ⟨M'.obj, hM'⟩) (M₁.map M' u')
      rw [← hc, Setting.restrictSection_baseFunction_smul, ← restrictSection_comp _ hB, huu] at h1
      have hc' : c = algebraMap R _ r := by
        obtain ⟨⟨b, y⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) (c - algebraMap R _ r)
        have h2 := congrArg χ hb
        have h3 (r : R) : χ (algebraMap R _ r) = algebraMap R K r := congr($hχ r)
        rw [map_mul, map_sub, h3, hau _ h1, sub_self, zero_mul, h3] at h2
        rw [(injective_iff_map_eq_zero _).1 hR b h2.symm, map_zero] at hb
        exact sub_eq_zero.1 ((IsLocalization.map_units _ y).mul_left_eq_zero.1 hb)
      rw [← hc, hc', Setting.restrictSection_baseFunction_smul]
      rfl
    refine ⟨M₁.obj, M.map M₁ u, inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away g))))), hr.ge hqg, fun w l ↦ ?_⟩
    rw [restrictSection_comp _ hB, key]
    exact StackModule.restrictSection_of_mem_sections hs (y := ⟨M₁.obj, hM₁⟩) l
  · obtain ⟨r', rfl, -⟩ := Setting.existsUnique_eq_baseFunction_smul M he t
    have := ht ⟨M'.obj, hM'⟩ (M.map M' h)
    rw [Setting.restrictSection_baseFunction_smul] at this
    rw [hR (hau _ this)]

end BundleQuotient

end
