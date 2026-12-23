/-
Sections over semistable families of bundles extend to smooth families.
-/
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous
import Canon.Lemmas.FurtherProofs.BundleQuotient.NormalFamilies
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Sections over semistable families extend to smooth families

A section of a line bundle over the semistable families of bundles that extends over valuation rings
extends to the smooth families with a dense set of semistable members: locally the base of such a
family is the spectrum of a normal domain.

## Main results

* `AlgebraicGeometry.Scheme.exists_isIntegrallyClosed_of_smooth`: normal affine neighbourhoods.
* `BundleQuotient.extendsTo_of_smooth`: smooth families.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open Scheme.Modules hiding pullback

/-- Each point of a smooth scheme has small affine neighbourhoods with a normal domain of
functions. -/
theorem AlgebraicGeometry.Scheme.exists_isIntegrallyClosed_of_smooth {k : Type u} [Field k]
    {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) [Smooth f] {U : S.Opens} {q : S} (hq : q ∈ U) :
    ∃ V : S.Opens, IsAffineOpen V ∧ q ∈ V ∧ V ≤ U ∧ IsDomain Γ(S, V) ∧
      IsIntegrallyClosed Γ(S, V) := by
  have hZ := irreducibleComponent_mem_irreducibleComponents q
  have hZ' := isOpen_of_mem_irreducibleComponents_of_smooth f hZ
  obtain ⟨V, hV, hqV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ ⟨_, hZ'⟩) ⟨hq, mem_irreducibleComponent⟩
  have : IsReduced S := isReduced_of_smooth f
  let φ : k →+* Γ(S, V) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom
  let _ := φ.toAlgebra
  have hφ : φ.Smooth := RingHom.Smooth.propertyIsLocal.respectsIso.2 (f.appLE ⊤ V le_top).hom
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appLE @Smooth f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
  have : Algebra.Smooth k Γ(S, V) := hφ
  have : IrreducibleSpace V.toScheme := Subtype.irreducibleSpace (X := S) ⟨⟨q, hqV⟩,
    isIrreducible_irreducibleComponent.isPreirreducible.open_subset V.isOpen
      (hVU.trans inf_le_right)⟩
  have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsDomain Γ(S, V) := V.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  exact ⟨V, hV, hqV, hVU.trans inf_le_left, this,
    FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_smooth k _⟩

/-- The generic point of an integral affine scheme lies in every open part that is not empty. -/
theorem AlgebraicGeometry.Scheme.preimage_eq_top_of_injective {R K : CommRingCat.{u}} [IsDomain R]
    (hK : IsField K) (φ : R ⟶ K) (hφ : Function.Injective φ) {O : (Spec R).Opens}
    (hO : (O : Set (Spec R)).Nonempty) : Spec.map φ ⁻¹ᵁ O = ⊤ := by
  have hd : DenseRange (PrimeSpectrum.comap φ.hom) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).2
      (((RingHom.injective_iff_ker_eq_bot φ.hom).1 hφ).le.trans bot_le)
  obtain ⟨t, ht⟩ := hd.exists_mem_open O.isOpen hO
  let := hK.toField
  exact top_unique fun t' _ ↦ Subsingleton.elim (α := PrimeSpectrum K) t t' ▸ ht

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
  {s : ∀ z,
    Γ((B.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
variable (hB : B.IsLineBundle)
  (hs : s ∈ (B.pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections)
  (hO : ExtendsOverValuationRings C s) {D : Setting C.toTwoChartCurve H} (hD : D.DetectsSemistable)

include hB hs hO hD

/-- Near each point of the base of a smooth family whose semistable members are dense sections
extend. -/
theorem exists_extendsTo {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} [Smooth y.base.hom]
    {U : y.base.left.Opens}
    (hU : ∀ {z} (f : z ⟶ y), Bun.HasSemistableAdjoint z ↔ f.base.left ⁻¹ᵁ U = ⊤)
    (hU' : Dense (U : Set y.base.left)) (q : y.base.left) :
    ∃ (z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (f : z ⟶ y), IsOpenImmersion f.base.left ∧
      q ∈ Set.range f.base.left ∧ ExtendsTo s z := by
  obtain ⟨W, hqW, g, hg⟩ :=
    (StatementNotions.isInvertible_of_rank_one (hB.isLocallyFree y)).exists_isGenerator q
  obtain ⟨V, hV, hqV, hVW, _, _⟩ := Scheme.exists_isIntegrallyClosed_of_smooth y.base.hom hqW
  obtain ⟨_, i, hi⟩ := BunG.exists_algebra_hom (S := y.base) hV.fromSpec
  obtain ⟨T, M, f, hf⟩ := BunG.exists_model_hom C y i
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k Γ(y.base.left, V)
    (FractionRing Γ(y.base.left, V)))
  obtain ⟨M'⟩ := BunG.nonempty_model T'
  have hfV : f.base.left = hV.fromSpec := by rw [hf, hi]
  have hfo : IsOpenImmersion f.base.left := by
    rw [hfV]
    exact hV.isOpenImmersion_fromSpec
  have hfr : Set.range f.base.left = V :=
    (congrArg (fun j : Spec Γ(y.base.left, V) ⟶ y.base.left ↦ Set.range j) hfV).trans
      hV.range_fromSpec
  have hW : ⊤ ≤ f.base.left ⁻¹ᵁ W := fun t _ ↦ hVW (hfr.le ⟨t, rfl⟩)
  refine ⟨M.obj, f, hfo, hfr.ge hqV, extendsTo_of_isIntegrallyClosed hB hs hO hD M
    (StackModule.isGenerator_pullSection hW hB hg) M' h ((hU (M.map M' h ≫ f)).2 ?_)⟩
  refine Scheme.preimage_eq_top_of_injective (R := .of Γ(y.base.left, V))
    (K := .of (FractionRing Γ(y.base.left, V))) (Field.toIsField _)
    (CommRingCat.ofHom (algebraMap _ _)) (IsFractionRing.injective _ _) (O := f.base.left ⁻¹ᵁ U) ?_
  obtain ⟨r, hrV, hrU⟩ := hU'.inter_open_nonempty _ V.isOpen ⟨q, hqV⟩
  obtain ⟨t, rfl⟩ := hfr.ge hrV
  exact ⟨t, hrU⟩

/-- **Sections extend to smooth families** whose semistable members are dense. -/
theorem extendsTo_of_smooth {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} [Smooth y.base.hom]
    {U : y.base.left.Opens}
    (hU : ∀ {z} (f : z ⟶ y), Bun.HasSemistableAdjoint z ↔ f.base.left ⁻¹ᵁ U = ⊤)
    (hU' : Dense (U : Set y.base.left)) : ExtendsTo s y := by
  have hres {z z' y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (f : z ⟶ z') (g : z' ⟶ y)
      (a : Γ(B.obj y, ⊤)) : restrictSection B f (restrictSection B g a) =
        restrictSection B (f ≫ g) a := (restrictSection_comp f hB g a).symm
  choose x m hm hq hx using exists_extendsTo hB hs hO hD hU hU'
  choose t ht ht' using hx
  have (i : y.base.left) : IsOpenImmersion (Bun.toBase.map (m i)).left := hm i
  obtain ⟨t₀, ht₀, huniq⟩ := StackModule.existsUnique_of_openCover hB m (fun q ↦ ⟨q, hq q⟩) t
    fun {i j z} f g hf hfg ↦ by
      have : IsOpenImmersion f.base.left := hf
      have hfo : IsOpenImmersion (f ≫ m i).base.left :=
        inferInstanceAs (IsOpenImmersion (f.base.left ≫ (m i).base.left))
      have : Smooth z.base.hom := Over.w (f ≫ m i).base ▸ inferInstance
      refine StackModule.eq_of_openCover fun q ↦ ?_
      obtain ⟨w, l, hl, hql, r, -, hr⟩ := exists_extendsTo hB hs hO hD
        (U := (f ≫ m i).base.left ⁻¹ᵁ U) (fun l ↦ hU (l ≫ f ≫ m i))
        (hU'.preimage (f ≫ m i).base.left.isOpenEmbedding.isOpenMap) q
      refine ⟨w, l, hl, hql, (hr _ fun v n ↦ ?_).trans (hr _ fun v n ↦ ?_).symm⟩
      · rw [hres, hres]
        exact ht i v _
      · rw [hres, hres]
        exact ht j v _
  have hspec {a : Γ(B.obj y, ⊤)} : (∀ (z : ObjectProperty.FullSubcategory Bun.HasSemistableAdjoint)
      (f : z.obj ⟶ y), restrictSection B f a = s z) ↔ ∀ i, restrictSection B (m i) a = t i := by
    refine ⟨fun h i ↦ ht' i _ fun z f ↦ (hres f (m i) a).trans (h z _), fun h ↦
      restrictSection_eq_of_openCover hB hs fun z f q ↦ ⟨x _, m _, hm _, hq (f.base.left q),
        fun w g ↦ ?_⟩⟩
    rw [← hres, h]
    exact ht _ w g
  exact ⟨t₀, hspec.2 ht₀, fun a ha ↦ huniq a (hspec.1 ha)⟩

end BundleQuotient

end
