import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.EmbeddingComposition
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FibreProducts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PointFunctors

/-!
# Sections of smooth maps and geometric points

Let the spectrum of `A` be a closed subscheme of the spectrum of `C`, and let `r : A → C` be a
smooth retraction. The fibre product of a scheme over the spectrum of `A` with the spectrum of `C`
has a section, whose image is the part over the subscheme. So the geometric points of the scheme are
geometric points of the fibre product.

## Main definitions and results

* `RefinedNotions.sectionFunctor`: the fibre products, with the geometric points on the section.
* `RefinedNotions.sectionInclusion`: the part of a scheme over the closed subscheme.
* `RefinedNotions.bijective_section`: the section of a fibre product.
-/

open CategoryTheory Functor WebsterWilliamson QuotientStack LisseEtale
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

open FibreProduct

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]
  {A C : Type} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C] {r : A →ₐ[k] C} {J : Ideal C}
  {a : A ≃ₐ[k] C ⧸ J} (ha : ∀ x, Ideal.Quotient.mk J (r x) = a x)

variable (a) in
/-- The functions on the spectrum of `C` on a scheme over the closed subscheme. -/
def restrictSection {R : Type} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) : C →ₐ[k] R :=
  (f.comp a.symm.toAlgHom).comp (Ideal.Quotient.mkₐ k J)

include ha in
theorem restrictSection_comp {R : Type} [CommRing R] [Algebra k R] (f : A →ₐ[k] R) :
    (restrictSection a f).comp r = f :=
  AlgHom.ext fun x ↦ congrArg f ((congrArg a.symm (ha x)).trans (a.symm_apply_apply x))

variable [Algebra.FiniteType k C]

/-- The fibre products with the spectrum of `C`, with the geometric points on the section. -/
def sectionFunctor : PointFunctor (affineStack k A) (affineStack k C) F where
  functor := baseChange F r
  isEtale_map {_ _ f} hf := etale_map (algHom_comp_ofAffine f) hf
  value P := P.value.comp (graph (restrictSection_comp ha P.scheme.ofAffine))
  value_comp_structureMap P := (AlgHom.comp_assoc ..).trans ((congrArg P.value.comp
    (graph_comp_inl_comp (restrictSection_comp ha P.scheme.ofAffine) P.scheme.structureMap)).trans
      P.value_comp_structureMap)
  value_comp {P Q f} hf := by
    refine (AlgHom.comp_assoc ..).trans ((congrArg P.value.comp (graph_comp_map
      (algHom_comp_ofAffine f) (restrictSection_comp ha Q.scheme.ofAffine)
        (restrictSection_comp ha P.scheme.ofAffine) ?_)).trans ((AlgHom.comp_assoc ..).symm.trans
          (congrArg (AlgHom.comp · (graph _)) hf)))
    exact congrArg (fun f ↦ restrictSection a f) (algHom_comp_ofAffine f)

include ha in
/-- The equations of the closed subscheme vanish on the section. -/
theorem graph_eq_zero (p : LisseEtale (affineStack k A) F) {z : FibreProduct p.ofAffine r}
    (hz : z ∈ (baseChangeObj F r p).ideal J) :
    graph (restrictSection_comp ha p.ofAffine) z = 0 := by
  refine (Ideal.map_le_iff_le_comap (K := RingHom.ker (graph (restrictSection_comp ha
    p.ofAffine)))).2 (fun c hc ↦ ?_) hz
  refine congr($(graph_comp_inr (restrictSection_comp ha p.ofAffine)) c).trans ?_
  exact (congrArg (fun x ↦ p.ofAffine (a.symm x)) (Ideal.Quotient.eq_zero_iff_mem.2 hc)).trans
    (by rw [map_zero, map_zero])

/-- The images of the geometric points lie on the section. -/
theorem ideal_le_prime (P : GeometricPoint (affineStack k A) F) :
    ((baseChange F r).obj P.scheme).ideal J ≤ ((sectionFunctor ha).point.obj P).prime.asIdeal :=
  fun _ hz ↦ (congrArg P.value (graph_eq_zero ha P.scheme hz)).trans (map_zero P.value)

/-- The section commutes with the conjugation by an automorphism of the field. -/
theorem value_comp_baseChangeConj (σ : F ≃ₐ[k] F) (P : GeometricPoint (affineStack k A) F) :
    ((PointFunctor.conj _ σ).value ((sectionFunctor ha).point.obj P)).comp
      ((baseChangeConj F r σ.symm).hom.app P.scheme).algHom =
        (sectionFunctor ha).value ((PointFunctor.conj _ σ).point.obj P) :=
  rfl

include ha in
/-- The part of a fibre product over the closed subscheme is the section. -/
theorem bijective_section (p : LisseEtale (affineStack k A) F) : Function.Bijective
    ((Ideal.Quotient.mkₐ k ((baseChangeObj F r p).ideal J)).comp (inl p.ofAffine r)) := by
  let I : Ideal (FibreProduct p.ofAffine r) := (baseChangeObj F r p).ideal J
  have h₀ := restrictSection_comp ha p.ofAffine
  let γ := graph h₀
  have h₁ (x : p.ring) : γ (inl p.ofAffine r x) = x := congr($(graph_comp_inl h₀) x)
  have h₂ : (Ideal.Quotient.mkₐ k I).comp ((inl p.ofAffine r).comp γ) = Ideal.Quotient.mkₐ k I := by
    refine hom_ext (D := FibreProduct p.ofAffine r ⧸ I) (AlgHom.ext fun c ↦ ?_)
      (AlgHom.ext fun c ↦ ?_)
    · exact congrArg (fun x ↦ Ideal.Quotient.mk I (inl p.ofAffine r x)) (h₁ c)
    · have h : γ (inr p.ofAffine r c) = p.ofAffine (a.symm (Ideal.Quotient.mk J c)) :=
        congr($(graph_comp_inr h₀) c)
      refine (congrArg (fun x ↦ Ideal.Quotient.mk I (inl p.ofAffine r x)) h).trans ?_
      refine (congrArg (Ideal.Quotient.mk I) congr($(inl_comp p.ofAffine r) _)).trans ?_
      refine Ideal.Quotient.eq.2
        ((congrArg (· ∈ I) (_root_.map_sub (inr p.ofAffine r) (r _) c)).mp ?_)
      exact Ideal.mem_map_of_mem (baseChangeObj F r p).ofAffine
        (Ideal.Quotient.eq.1 ((ha _).trans (a.apply_symm_apply _)))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · rw [← h₁ x]
    exact graph_eq_zero ha p ((Ideal.Quotient.eq_zero_iff_mem (I := I)).1 hx)
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    exact ⟨γ z, congr($h₂ z)⟩

variable (hr : r.toRingHom.FormallySmooth)

/-- The part of a scheme over the spectrum of `C` that lies over the closed subscheme. -/
def sectionInclusion :
    chartFibre F (isSmooth_embeddedPoint (a := a)) ⟶ lisseMap F (isSmooth_affineMap hr) where
  app q := .mk (p := (chartFibre F (isSmooth_embeddedPoint (a := a))).obj q)
    (q := (lisseMap F (isSmooth_affineMap hr)).obj q) (Ideal.Quotient.mkₐ k (q.ideal J)) rfl 1
    (AlgHom.ext fun x ↦ congrArg (q.overQuotient J) (ha x).symm)
  naturality _ _ _ := Hom.ext rfl rfl

instance : IsIso (whiskerLeft (baseChange F r) (sectionInclusion ha hr) ≫ baseChangeProj hr) := by
  have h (p : LisseEtale (affineStack k A) F) : IsIso ((whiskerLeft (baseChange F r)
      (sectionInclusion ha hr) ≫ baseChangeProj hr).app p) :=
    isIso_of_bijective _ (bijective_section ha p)
  exact NatIso.isIso_of_isIso_app _

end RefinedNotions
