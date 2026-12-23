/-
Isotopic foams in space between two sl2 webs are one 2-morphism.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.AllFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.IsotopicFoams

/-!
# Isotopic foams are the same 2-morphism

Two foams in space between the same `sl₂` webs that are taken to each other by an isotopy fixing the
boundary evaluate equally, however they are closed off, so they are the same 2-morphism of
`FoamCat.Sl2.AllWebs m False ℤ`.

* `FoamCat.Sl2.AllWebs.isClassOf_iff_of_ambientlyHomeomorphic`
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2.AllWebs

variable {m M k a : ℕ} {U : Set (ℝ × ℝ)} {ℓ : Labels m} {x y : AllWebs m False ℤ} {f g : x ⟶ y}

/-- Foams that evaluate equally have the same 2-morphism. -/
private theorem IsClassOf.of_polynomialValue_eq {P Q : LocalTerm 2} {η : f ⟶ g}
    (hP : IsPiece M k a U (labelLevel ℓ) f.hom.1 g.hom.1 P)
    (h : ∀ {H H' : ℤ × ℤ →₀ ℤ} {V W : FoamBetween (web H) (web H')},
      SeenAt M f.hom.1.length a (k, 0) (height (labelLevel ℓ) f.hom.1)
        (height (labelLevel ℓ) g.hom.1) H H' → P.IsRealizedBy U V → Q.IsRealizedBy U W →
          ∀ (A : FoamBetween PlaneWeb.empty (web H)) (B : FoamBetween (web H') PlaneWeb.empty),
            ((A.stack V).stack B).polynomialValue 2 ℤ = ((A.stack W).stack B).polynomialValue 2 ℤ)
    (hη : IsClassOf M k a U ℓ P η) : IsClassOf M k a U ℓ Q η := by
  obtain ⟨σ, hσ, hη, h'⟩ := hη
  refine ⟨σ, hσ, hη, fun H H' W hH hW => ?_⟩
  obtain ⟨V, hV⟩ := hP H H' hH
  simpa only [h hH hV hW] using h' H H' V hH hV

/-- **Isotopic foams in space are the same 2-morphism.** If the pieces `P` and `Q` in the disc `U`
are isotopic in all closed webs in which the webs `f` and `g` are seen, then they are the class of
the same 2-morphism. -/
theorem isClassOf_iff_of_ambientlyHomeomorphic {P Q : LocalTerm 2}
    (hP : IsPiece M k a U (labelLevel ℓ) f.hom.1 g.hom.1 P)
    (hQ : IsPiece M k a U (labelLevel ℓ) f.hom.1 g.hom.1 Q)
    (h : ∀ {H H' : ℤ × ℤ →₀ ℤ} {V W : FoamBetween (web H) (web H')},
      SeenAt M f.hom.1.length a (k, 0) (height (labelLevel ℓ) f.hom.1)
        (height (labelLevel ℓ) g.hom.1) H H' → P.IsRealizedBy U V → Q.IsRealizedBy U W →
          V.AmbientlyHomeomorphic W) (η : f ⟶ g) :
    IsClassOf M k a U ℓ P η ↔ IsClassOf M k a U ℓ Q η := by
  have key {H H' : ℤ × ℤ →₀ ℤ} {V W : FoamBetween (web H) (web H')}
      (h : V.AmbientlyHomeomorphic W) (A : FoamBetween PlaneWeb.empty (web H))
      (B : FoamBetween (web H') PlaneWeb.empty) :
      ((A.stack V).stack B).polynomialValue 2 ℤ = ((A.stack W).stack B).polynomialValue 2 ℤ :=
    (((FoamBetween.AmbientlyHomeomorphic.refl A).stack h).stack (.refl B)).polynomialValue_eq 2 ℤ
  exact ⟨.of_polynomialValue_eq hP fun hH hV hW => key (h hH hV hW),
    .of_polynomialValue_eq hQ fun hH hV hW A B => (key (h hH hW hV) A B).symm⟩

end FoamCat.Sl2.AllWebs
