import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple

/-!
# Universality after universal arrows

An arrow to a value of a map of categories of operators that is universal over a map of pointed
sets stays so after a universal arrow, and if it is universal over the identity of one point after
a universal arrow onto one object, the remaining arrow is universal for the functor on objects
over one point.  So universal values read as adjunction units of the pullbacks.

## Main results

* `LanglandsTheory.Hecke.isUniversalOver_comp_of_isUniversalArrow`
* `LanglandsTheory.Hecke.isUniversalArrowTo_of_isUniversalOver`
-/

universe w u u' v v'

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsSpectral

namespace LanglandsTheory.Hecke

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}}

/-- **Universality is kept after a universal arrow.** -/
theorem isUniversalOver_comp_of_isUniversalArrow {R : E' ⥤ E} {x a : E} {y : E'}
    {r b c d : FinPtd.{w}} {φ₀ : r ⟶ b} {φ : b ⟶ c} {ψ : c ⟶ d} {u : x ⟶ a}
    (hR : R ⋙ P = Q)
    (hu : IsUniversalArrow P u) (hφ₀ : P.IsHomLift φ₀ u) {θ : a ⟶ R.obj y}
    (hθ : P.IsHomLift φ θ)
    (h : IsUniversalOver P Q R φ ψ θ) : IsUniversalOver P Q R (φ₀ ≫ φ) ψ (u ≫ θ) := by
  intro W g hg
  have := hu.isStronglyCocartesian hφ₀
  obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := Functor.IsStronglyCocartesian.universal_property P φ₀ u (φ ≫ ψ)
    _ (Category.assoc φ₀ φ ψ) g
  obtain ⟨f, ⟨hf, e'⟩, huniq'⟩ := h χ hχ
  refine ⟨f, ⟨hf, by rw [Category.assoc, e', e]⟩, fun f' hf' => huniq' f' ⟨hf'.1, ?_⟩⟩
  refine huniq _ ⟨?_, (Category.assoc _ _ _).symm.trans hf'.2⟩
  have := hf'.1
  have : P.IsHomLift ψ (R.map f') := by
    subst hR
    subst_hom_lift (R ⋙ P) ψ f'
    exact IsHomLift.map P _
  infer_instance

/-- **Universality over the identity of one point gives universality on objects over one point.** -/
theorem isUniversalArrowTo_of_isUniversalOver (hP : IsOperatorCategory P)
    (hQ : IsOperatorCategory Q) (R : OperatorMap Q P) {x : E} {r : FinPtd.{w}}
    {φ : r ⟶ FinPtd.of.{w} 1} {X : Colour P} {u : x ⟶ X.1} (hu : IsUniversalArrow P u)
    (hφ : P.IsHomLift φ u) {Y : Colour Q} (Θ : X ⟶ R.colour Y)
    (h : IsUniversalOver P Q R.functor φ (𝟙 (FinPtd.of 1)) (u ≫ Θ.1)) :
    (colourFunctor hQ hP R).IsUniversalArrowTo Θ := by
  intro W
  change Function.Bijective fun f : Y ⟶ W => Θ ≫ (colourFunctor hQ hP R).map f
  have hlift : ∀ g : X ⟶ R.colour W, P.IsHomLift (φ ≫ 𝟙 _) (u ≫ g.1) := fun g => by
    have := g.2
    infer_instance
  refine ⟨fun f f' e => ?_, fun g => ?_⟩
  · have e' : Θ.1 ≫ R.functor.map f.1 = Θ.1 ≫ R.functor.map f'.1 := congrArg Subtype.val e
    obtain ⟨k, -, huniq⟩ := h (W := W.1) _ (hlift (Θ ≫ (colourFunctor hQ hP R).map f))
    refine Subtype.ext ((huniq f.1 ⟨f.2, Category.assoc _ _ _⟩).trans
      (huniq f'.1 ⟨f'.2, (Category.assoc _ _ _).trans ?_⟩).symm)
    exact congrArg (u ≫ ·) e'.symm
  · obtain ⟨f, ⟨hf, e⟩, -⟩ := h (W := W.1) _ (hlift g)
    refine ⟨⟨f, hf⟩, colourHom_ext hu ?_⟩
    exact (Category.assoc _ _ _).symm.trans e

end LanglandsTheory.Hecke
