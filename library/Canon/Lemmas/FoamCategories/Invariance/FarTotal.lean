/-
Exchanging the factors of a composite of complexes of 1-morphisms term by term.
-/
import Canon.FoamCategories.ComplexComposite
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Exchanging the factors of a composite of complexes term by term

If in a bicategory the composites of the terms of `K` and `L` are isomorphic to those of the terms
of `L'` and `K'` in the other order, naturally in both differentials, the composite of `K` and `L`
is isomorphic to that of `L'` and `K'` (`FoamCat.hcompComplexExchangeIso`); the isomorphism
carries the sign rule of total complexes.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

set_option backward.isDefEq.respectTransparency false in
/-- Composites of complexes whose terms exchange naturally are isomorphic. -/
def hcompComplexExchangeIso {a b b' c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (L' : BoundedHomComplex a b') (K' : BoundedHomComplex b' c)
    (e : ∀ p q, K.1.X p ≫ L.1.X q ≅ L'.1.X q ≫ K'.1.X p)
    (he₁ : ∀ p p' q, p + 1 = p' →
      K.1.d p p' ▷ L.1.X q ≫ (e p' q).hom = (e p q).hom ≫ L'.1.X q ◁ K'.1.d p p')
    (he₂ : ∀ p q q', q + 1 = q' →
      K.1.X p ◁ L.1.d q q' ≫ (e p q').hom = (e p q).hom ≫ L'.1.d q q' ▷ K'.1.X p) :
    (hcompComplex K L).1 ≅ (hcompComplex L' K').1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  haveI := precomposing_additive a b' c
  haveI : ∀ f : a ⟶ b', ((precomposing a b' c).obj f).Additive :=
    precomposing_obj_additive a b' c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b' c) L'.2 K'.2
  let A := (((precomposing a b c).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).obj K.1).obj L.1
  let A' := (((precomposing a b' c).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).obj L'.1).obj K'.1
  let α : A ≅ A'.flip := Hom.isoOfComponents
    (fun p => Hom.isoOfComponents (fun q => e p q) fun q q' hq => (he₂ p q q' hq).symm)
    fun p p' hp => by
      ext q
      exact (he₁ p p' q hp).symm
  haveI : A.HasTotal (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI : A'.HasTotal (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b' c) L'.2 K'.2
  HomologicalComplex₂.total.mapIso α (ComplexShape.up ℤ) ≪≫ A'.totalFlipIso (ComplexShape.up ℤ)

end FoamCat

end
