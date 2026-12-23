import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CoordinateCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LeftExactWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SectionFunctor
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SectionStalks

/-!
# Weights and smooth retractions

Let the spectrum of `A` be a closed subscheme of the spectrum of `C`, and let `r : A → C` be a
smooth retraction to it. A Weil system on the subscheme has the weights of its direct image on the
spectrum of `C`, and those of its inverse image under `r`.

## Main definitions and results

* `RefinedNotions.hasClosedSupport`: the Weil systems with support in a closed subscheme.
* `RefinedNotions.sectionImage`: the direct image under a smooth map.
* `RefinedNotions.hasPointwiseWeights_of_chartImage`: the weights of the direct image.
* `RefinedNotions.hasPointwiseWeights_of_inverseImage`: the weights of the inverse image.
-/

open CategoryTheory Limits Functor Opposite WebsterWilliamson QuotientStack LisseEtale
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

open FibreProduct

section Support

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {C : Type} [CommRing C] [Algebra k C] {J : Ideal C} {O : Type}
  [CommRing O]

variable (F J O) in
/-- The Weil systems on the spectrum of `C` with support in a closed subscheme. -/
abbrev hasClosedSupport : ObjectProperty (WeilSystem (affineStack k C) F O) :=
  ObjectProperty.inverseImage IsZero (Weil.restriction F (idealEquations J).openPart O)

theorem hasClosedSupport.subsingleton {V : WeilSystem (affineStack k C) F O}
    (hV : hasClosedSupport F J O V) (m : ℕᵒᵖ) (q : LisseEtale (affineStack k C) F)
    (hq : q.ideal J = ⊤) : Subsingleton ((V.obj.a.obj m).obj.obj (op q)) := by
  let U : OpenPart (affineStack k C) := (idealEquations J).openPart
  have hq' : q.point ∈ U.1 q.ring := hq
  let q' : LisseEtale (Weil.openSubstack U) F :=
    ⟨⟨q.ring, q.structureMap, ⟨q.point, hq'⟩⟩, q.finiteType, Weil.isSmooth_mk q.isSmooth hq'⟩
  let G := forgetSystem (Weil.openSubstack U) F O ⋙
    (evaluation _ _).obj m ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q')
  exact ModuleCat.subsingleton_of_isZero (G.map_isZero hV)

/-- Direct images from a closed subscheme have support there. -/
theorem hasClosedSupport_chartImage {S : QuotientStack k} {x : S.Points (C ⧸ J)} (hx : IsSmooth x)
    (V : WeilSystem S F O) : hasClosedSupport F J O ((Weil.chartImage F hx O).obj V) := by
  let U : OpenPart (affineStack k C) := (idealEquations J).openPart
  refine (IsZero.iff_id_eq_zero _).2 ((forgetSystem (Weil.openSubstack U) F O).map_injective
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦ ?_)))))
  have h : ((Weil.openInclusion F U).obj q).ideal J = ⊤ := q.point.2
  have := subsingleton_sections hx (K := V.obj.a.obj m) h
  exact IsZero.eq_of_tgt (ModuleCat.isZero_of_subsingleton ((V.obj.a.obj m).obj.obj
    (op ((chartFibre F hx).obj ((Weil.openInclusion F U).obj q))))) _ _

end Support

/-- The weights of the restriction to a closed substack. -/
theorem hasPointwiseWeights_cokernel_counit {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] {V : WeilSystem S F O} {X : Set ℤ} (h : HasPointwiseWeights V X)
    (U : OpenPart S) : HasPointwiseWeights
      ((cokernel (Adjunction.ofIsRightAdjoint (Weil.restriction F U O)).counit).obj V) X := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U O)
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (.ofIsLeftAdjoint _)
  refine h.map (cokernel adj.counit) fun {V u} h P n f hn α hα ↦ ?_
  by_cases hP : P.point ∈ U.1 F
  · exact absurd hα (not_withEigenvalue_frobeniusStalk f (isZero_memberStalk_closed hP V))
  · have := isIso_systemStalk_map f ((cokernel.π adj.counit).app V)
      (isIso_memberStalk_cokernel_π hP V)
    exact h P n f hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso
      (asIso ((systemStalk f).map ((cokernel.π adj.counit).app V))))).2 hα)

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {A C : Type} [CommRing A]
  [CommRing C] [Algebra k A] [Algebra k C] {r : A →ₐ[k] C} {J : Ideal C} {a : A ≃ₐ[k] C ⧸ J}
  (ha : ∀ x, Ideal.Quotient.mk J (r x) = a x) (hr : r.toRingHom.FormallySmooth)

section

variable [Algebra.IsSeparable k F]

/-- The parts over the closed subscheme are compatible with the conjugates of schemes. -/
theorem sectionInclusion_app_conj (σ : F ≃ₐ[k] F) (q : LisseEtale (affineStack k C) F) :
    chartFibreConj F (isSmooth_embeddedPoint (a := a)) σ q ≫
        (sectionInclusion ha hr).app ((LisseEtale.conj σ).obj q) =
      (LisseEtale.conj σ).map ((sectionInclusion ha hr).app q) ≫
        lisseMapConj F (isSmooth_affineMap hr) σ q :=
  Hom.ext (AlgHom.ext fun _ ↦ rfl) (Subsingleton.elim (α := PUnit) _ _)

variable [Algebra.FiniteType k C]

/-- The projections of fibre products are compatible with the conjugates of schemes. -/
theorem baseChangeProj_app_conj (σ : F ≃ₐ[k] F) (p : LisseEtale (affineStack k A) F) :
    lisseMapConj F (isSmooth_affineMap hr) σ ((baseChange F r).obj p) ≫
      (lisseMap F (isSmooth_affineMap hr)).map ((baseChangeConj F r σ).hom.app p) ≫
        (baseChangeProj hr).app ((LisseEtale.conj σ).obj p) =
      (LisseEtale.conj σ).map ((baseChangeProj hr).app p) :=
  Hom.ext (AlgHom.ext fun _ ↦ rfl) (Subsingleton.elim (α := PUnit) _ _)

/-- The part of a fibre product over the closed subscheme is the first factor. -/
def sectionIso : baseChange F r ⋙ chartFibre F (isSmooth_embeddedPoint (a := a)) ≅ 𝟭 _ :=
  asIso (whiskerLeft (baseChange F r) (sectionInclusion ha hr) ≫ baseChangeProj hr)

/-- The image of a geometric point, as a point of the closed subscheme. -/
theorem prime_sectionFunctor (P : GeometricPoint (affineStack k A) F) :
    ((sectionFunctor ha).point.obj P).prime =
      (P.prime.comap ((sectionIso ha hr).inv.app P.scheme).algHom.toRingHom).comap
        (Ideal.Quotient.mk (((baseChange F r).obj P.scheme).ideal J)) := by
  obtain ⟨Q, hQ⟩ := exists_comap_quotientMk_eq (ideal_le_prime ha P)
  let e := (sectionIso ha hr).app P.scheme
  have h₁ : Q.comap e.hom.algHom.toRingHom = P.prime :=
    (congrArg (PrimeSpectrum.comap (inl P.scheme.ofAffine r).toRingHom) hQ).trans
      congr(P.prime.comap ($(graph_comp_inl
        (restrictSection_comp ha P.scheme.ofAffine))).toRingHom)
  rw [← hQ, ← h₁]
  refine congrArg (PrimeSpectrum.comap (Ideal.Quotient.mk
    (((baseChange F r).obj P.scheme).ideal J))) ?_
  exact congr(Q.comap ($(e.hom_inv_id)).algHom.toRingHom).symm

end

variable [Fintype k] [Algebra.FiniteType k C]

section

variable [Algebra.IsAlgebraic k F] (O : Type) [CommRing O]

variable (F) in
/-- The direct image of Weil systems under a smooth map of spectra. -/
def sectionImage : WeilSystem (affineStack k C) F O ⥤ WeilSystem (affineStack k A) F O :=
  have := isContinuous_baseChange (F := F) hr
  Weil.mapSystem ((baseChange F r).sheafPushforwardContinuous _ _ _)
    (siteConj (baseChangeConj F r (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm))

instance : (sectionImage F hr O).Additive where

instance : PreservesFiniteLimits (sectionImage F hr O) :=
  have := isContinuous_baseChange (F := F) hr
  preservesFiniteLimits_of_forgetSystem (G := (baseChange F r).sheafPushforwardContinuous _ _ _)
    (Iso.refl _)

variable (F) in
/-- The map from a Weil system to the direct image of its inverse image. -/
def sectionUnit : 𝟭 _ ⟶ Weil.inverseImage F (isSmooth_affineMap hr) O ⋙ sectionImage F hr O :=
  have := isContinuous_baseChange (F := F) hr
  siteSystemUnit (baseChangeProj hr) (inverseImageConj_hom_app F (isSmooth_affineMap hr) O _)
    (isGivenBy_siteConj (baseChangeConj F r _)) (baseChangeProj_app_conj hr _)

variable (F) in
/-- The map from the inverse image to the direct image from the closed subscheme. -/
def sectionRestriction : Weil.inverseImage F (isSmooth_affineMap hr) O ⟶
    Weil.chartImage F (isSmooth_embeddedPoint (a := a)) O :=
  siteSystemHom (sectionInclusion ha hr) (chartImageConj_hom_app F isSmooth_embeddedPoint O _)
    (inverseImageConj_hom_app F (isSmooth_affineMap hr) O _) (sectionInclusion_app_conj ha hr _)

/-- A Weil system on the closed subscheme is a subsystem of the direct image under the retraction of
its direct image. -/
theorem mono_sectionUnit_comp (V : WeilSystem (affineStack k A) F O) :
    Mono ((sectionUnit F hr O).app V ≫
      (sectionImage F hr O).map ((sectionRestriction F ha hr O).app V)) := by
  have := isContinuous_baseChange (F := F) hr
  let σ : F ≃ₐ[k] F := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
  have h := siteSystemUnit_comp_siteSystemHom (baseChangeProj hr) (sectionInclusion ha hr)
    (inverseImageConj_hom_app F (isSmooth_affineMap hr) O σ)
    (chartImageConj_hom_app F isSmooth_embeddedPoint O σ)
    (isGivenBy_siteConj (baseChangeConj F r σ)) (baseChangeProj_app_conj hr σ)
    (sectionInclusion_app_conj ha hr σ)
  exact Eq.subst (motive := fun f ↦ Mono (f.app V)) h.symm (mono_siteSystemUnit
    (whiskerLeft (baseChange F r) (sectionInclusion ha hr) ≫ baseChangeProj hr)
    (chartImageConj_hom_app F isSmooth_embeddedPoint O σ)
    (isGivenBy_siteConj (baseChangeConj F r σ)) _ V)

end

variable [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {X : Set ℤ}

include ha in
/-- Let a mixed Weil system have support in a closed subscheme. Its direct image under a smooth
retraction to the subscheme is mixed with the same weights. -/
theorem hasPointwiseWeights_sectionImage {V : WeilSystem (affineStack k C) F O}
    (hV : hasClosedSupport F J O V) (h : HasPointwiseWeights V X) :
    HasPointwiseWeights ((sectionImage F hr O).obj V) X := by
  have : (sectionFunctor (F := F) ha).functor.IsContinuous (lisseEtaleTopology (affineStack k A) F)
    (lisseEtaleTopology (affineStack k C) F) := isContinuous_baseChange hr
  refine h.map_of_leftExact (sectionImage F hr O) (hasClosedSupport F J O) hV fun {V u} hV h ↦ ?_
  exact hasStalkWeights_of_chartFibreIso (U := sectionFunctor ha) (sectionIso ha hr)
    (prime_sectionFunctor ha hr) (baseChangeConj F r _)
      (fun P ↦ value_comp_baseChangeConj ha _ P) hV.subsingleton h

variable {V : WeilSystem (affineStack k A) F O}

include ha hr in
/-- A Weil system on a closed subscheme has the weights of its direct image, if there is a smooth
retraction to the subscheme. -/
theorem hasPointwiseWeights_of_chartImage (h : HasPointwiseWeights
    ((Weil.chartImage F (isSmooth_embeddedPoint (a := a)) O).obj V) X) : HasPointwiseWeights V X :=
  have := mono_sectionUnit_comp ha hr O V
  (hasPointwiseWeights_sectionImage ha hr
    (hasClosedSupport_chartImage isSmooth_embeddedPoint V) h).of_mono
      ((sectionUnit F hr O).app V ≫
        (sectionImage F hr O).map ((sectionRestriction F ha hr O).app V))

/-- A Weil system has the weights of its inverse image under a smooth map with a section. -/
theorem hasPointwiseWeights_of_inverseImage {e : C →ₐ[k] A} (he : e.comp r = .id k A)
    (h : HasPointwiseWeights ((Weil.inverseImage F (isSmooth_affineMap hr) O).obj V) X) :
    HasPointwiseWeights V X := by
  have he' (x : A) : e (r x) = x := congr($he x)
  let J : Ideal C := RingHom.ker e
  let a : A ≃ₐ[k] C ⧸ J :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := e) fun x ↦ ⟨r x, he' x⟩).symm
  have ha (x : A) : Ideal.Quotient.mk J (r x) = a x := (AlgEquiv.eq_symm_apply _).2 (he' x)
  let W := (Weil.inverseImage F (isSmooth_affineMap hr) O).obj V
  let θ : W ⟶ (Weil.chartImage F (isSmooth_embeddedPoint (a := a)) O).obj V :=
    (sectionRestriction F ha hr O).app V
  let U : OpenPart (affineStack k C) := (idealEquations J).openPart
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U O)
  obtain ⟨t, ht⟩ := CokernelCofork.IsColimit.desc' (isColimitCokernelApp adj.counit W) θ
    ((counit_comp_eq_zero_iff adj).2
      ((hasClosedSupport_chartImage isSmooth_embeddedPoint V).eq_of_tgt _ _))
  let s := (sectionUnit F hr O).app V ≫ (sectionImage F hr O).map ((cokernel.π adj.counit).app W)
  have hs : s ≫ (sectionImage F hr O).map t = (sectionUnit F hr O).app V ≫
      (sectionImage F hr O).map ((sectionRestriction F ha hr O).app V) :=
    (Category.assoc _ _ _).trans (congrArg ((sectionUnit F hr O).app V ≫ ·)
      (((sectionImage F hr O).map_comp _ _).symm.trans (congrArg (sectionImage F hr O).map ht)))
  have := mono_sectionUnit_comp ha hr O V
  have : Mono s := mono_of_mono_fac hs
  exact (hasPointwiseWeights_sectionImage ha hr (kernel_cokernel_counit adj W)
    (hasPointwiseWeights_cokernel_counit h U)).of_mono s

end RefinedNotions
