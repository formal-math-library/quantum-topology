/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.PrLExchange.CartesianCube
import Canon.Lemmas.InfinityCat.PrLExchange.UniversalFunctors

/-!
# Right adjointable squares from universal functors

In a family of infinity-categories let the functors along `g₀` and `g₁` be universal, as tensor
products are, and let the functor along `e` have a right adjoint.  Then the functor that extends it
has one too, and the square is right adjointable.  Around a cube this makes the last face right
adjointable: tensoring a left adjoint is natural in the other factor.

## Main results

* `InfinityCat.exists_isRightAdjointableAlong_of_isUniversalFor`
* `InfinityCat.isRightAdjointableAlong_of_universal_cube`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{u} P] [Quiver.IsThin P] {X : SSet.{u}} {p : X ⟶ nerve P}
  [InnerFibration p]
  {R S R' S' T U T' U' : P} {e : R ⟶ S} {f : R ⟶ R'} {f' : S ⟶ S'} {e' : R' ⟶ S'}
  {d : T ⟶ U} {h : T ⟶ T'} {h' : U ⟶ U'} {d' : T' ⟶ U'}
  {g₀ : R ⟶ T} {g₁ : S ⟶ U} {g₀' : R' ⟶ T'} {g₁' : S' ⟶ U'}

/-- **A left adjoint extends** along universal functors, and the square is right adjointable. -/
theorem exists_isRightAdjointableAlong_of_isUniversalFor (hp : IsCoCartesianFibration p)
    {E : Transport p e} {G₀ : Transport p g₀} {G₁ : Transport p g₁} {D : Transport p d}
    {M : ∀ Y : SSet.QCat.{u}, (fibreQCat p R ⟶ Y) → Prop}
    {M' : ∀ Y : SSet.QCat.{u}, (fibreQCat p S ⟶ Y) → Prop}
    (h₀ : IsUniversalFor.{w} M G₀.functor) (h₁ : IsUniversalFor.{w} M' G₁.functor)
    (hT : HasSmall.{w} (fibreQCat p T)) (hU : HasSmall.{w} (fibreQCat p U))
    {r : fibreQCat p S ⟶ fibreQCat p R} (adj : Bicategory.Adjunction E.functor r)
    (hr : M' _ (r ≫ G₀.functor)) (hD : SSet.PreservesSmallColimits.{w} D.functor.hom) :
    (∃ ψ : fibreQCat p U ⟶ fibreQCat p T, Nonempty (Bicategory.Adjunction D.functor ψ) ∧
      SSet.PreservesSmallColimits.{w} ψ.hom) ∧ IsRightAdjointableAlong p e g₀ g₁ d := by
  obtain ⟨α, hα⟩ := ComplementaryLemmas.exists_isCompatibleTransformation hp
    (Subsingleton.elim (e ≫ g₁) (g₀ ≫ d)) E G₀ G₁ D
  obtain ⟨ψ, adj', hψ, hm⟩ := h₀.exists_adjunction h₁ hT hU adj hr hD α.symm
  exact ⟨⟨ψ, ⟨adj'⟩, hψ⟩, E, G₀, G₁, D, α, hα, r, ψ, adj, adj', hm⟩

/-- **Tensoring a left adjoint is natural in the other factor**: the last face of a cube is right
adjointable. -/
theorem isRightAdjointableAlong_of_universal_cube (hp : IsCoCartesianFibration p)
    {E : Transport p e} {G₀ : Transport p g₀} {G₁ : Transport p g₁} {D : Transport p d}
    {E' : Transport p e'} {G₀' : Transport p g₀'} {G₁' : Transport p g₁'} {D' : Transport p d'}
    {H₀ : Transport p h} {H₁ : Transport p h'}
    {M : ∀ Y : SSet.QCat.{u}, (fibreQCat p R ⟶ Y) → Prop}
    {N : ∀ Y : SSet.QCat.{u}, (fibreQCat p S ⟶ Y) → Prop}
    {M' : ∀ Y : SSet.QCat.{u}, (fibreQCat p R' ⟶ Y) → Prop}
    {N' : ∀ Y : SSet.QCat.{u}, (fibreQCat p S' ⟶ Y) → Prop}
    (h₀ : IsUniversalFor.{w} M G₀.functor) (h₁ : IsUniversalFor.{w} N G₁.functor)
    (h₀' : IsUniversalFor.{w} M' G₀'.functor) (h₁' : IsUniversalFor.{w} N' G₁'.functor)
    (hT : HasSmall.{w} (fibreQCat p T)) (hU : HasSmall.{w} (fibreQCat p U))
    (hT' : HasSmall.{w} (fibreQCat p T')) (hU' : HasSmall.{w} (fibreQCat p U'))
    {r : fibreQCat p S ⟶ fibreQCat p R} (adj : Bicategory.Adjunction E.functor r)
    (hr : N _ (r ≫ G₀.functor))
    {r' : fibreQCat p S' ⟶ fibreQCat p R'} (adj' : Bicategory.Adjunction E'.functor r')
    (hr' : N' _ (r' ≫ G₀'.functor)) (hD : SSet.PreservesSmallColimits.{w} D.functor.hom)
    (hD' : SSet.PreservesSmallColimits.{w} D'.functor.hom)
    (hH₀ : SSet.PreservesSmallColimits.{w} H₀.functor.hom)
    (hH₁ : SSet.PreservesSmallColimits.{w} H₁.functor.hom)
    (hG : GeneratesSmall.{w} (fibreQCat p U).obj (Set.range (G₁.functor.hom.app (op ⦋0⦌))))
    (hw : (indexFunctor p).PreservesCartesianAlong e f f' e') :
    IsRightAdjointableAlong p d h h' d' := by
  obtain ⟨⟨ψ, ⟨a⟩, hψ⟩, k⟩ := exists_isRightAdjointableAlong_of_isUniversalFor hp h₀ h₁ hT hU adj hr
    hD
  obtain ⟨⟨ψ', ⟨a'⟩, hψ'⟩, k'⟩ := exists_isRightAdjointableAlong_of_isUniversalFor hp h₀' h₁' hT'
    hU' adj' hr' hD'
  exact isRightAdjointableAlong_of_cube hp (E.hasCartesianAlong adj) hw k.preservesCartesianAlong
    k'.preservesCartesianAlong a a' hH₀ hH₁ hψ hψ' G₁ hG

end InfinityCat

end
