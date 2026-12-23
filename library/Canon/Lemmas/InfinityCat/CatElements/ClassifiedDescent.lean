import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedUnique
import Canon.Lemmas.InfinityCat.CatTransfer.ClassifiedHomotopy
import Canon.Lemmas.InfinityCat.CatTransfer.LocalizationUlift

/-!
# Diagrams that classify a fibration after a localisation of its base

The diagram that classifies a coCartesian fibration is unique up to natural equivalence.  So if
`L : C ⟶ D` is a localisation, a diagram on `D` classifies a coCartesian fibration over `D` as soon
as its restriction to `C` classifies the pullback to `C`.

## Main results

* `InfinityCat.IsClassifyingEquivalence.areNaturallyEquivalent`: uniqueness of the diagram.
* `InfinityCat.exists_isClassifyingEquivalence_of_isLocalizationAt`: the descent.
-/

universe u

open CategoryTheory Simplicial SSet CobordismGeneral.Localisation

namespace InfinityCat

variable {C D X : SSet.{u}} [Quasicategory D] {q : X ⟶ D}
  {p p' : SSet.uliftFunctor.{u + 1, u}.obj D ⟶ CatInfty.{u}}

/-- Two diagrams that classify the same fibration are naturally equivalent. -/
theorem IsClassifyingEquivalence.areNaturallyEquivalent {e : catElements p ⟶ X}
    {e' : catElements p' ⟶ X} (h : IsClassifyingEquivalence p q e)
    (h' : IsClassifyingEquivalence p' q e') : AreNaturallyEquivalent p p' := by
  have := h.1.1
  obtain ⟨H, h₀, h₁, hH⟩ := exists_transformation_of_isClassifyingEquivalence h h' (𝟙 X)
    (Category.id_comp _) fun _ ha => ha
  refine ⟨H, h₀, h₁, fun ⟨k⟩ => ?_⟩
  let c : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩) := Edge.mk _
    ((δ_one_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₀))
    ((δ_zero_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₁))
  exact isInvertibleEdge_of_edge_eq (f := c) rfl (isInvertibleEdge_of_areNaturallyEquivalentOver
    h h' (CatTransfer.isEquivalenceOver_refl q) k c (hH k c rfl))

/-- **Classification descends along localisations.**  A diagram classifies a coCartesian fibration
when it does so after pulling both back along a localisation of the base. -/
theorem exists_isClassifyingEquivalence_of_isLocalizationAt [Quasicategory C] {L : C ⟶ D}
    {S : C _⦋1⦌ → Prop} (hL : IsLocalizationAt S L) (hq : IsCoCartesianFibration q) {Z : SSet.{u}}
    {t : Z ⟶ X} {r : Z ⟶ C} (sq : IsPullback t r q L)
    {e : catElements (SSet.uliftFunctor.{u + 1, u}.map L ≫ p) ⟶ Z}
    (he : IsClassifyingEquivalence (SSet.uliftFunctor.{u + 1, u}.map L ≫ p) r e) :
    ∃ f, IsClassifyingEquivalence p q f := by
  obtain ⟨p', f', hf'⟩ := exists_isClassifyingEquivalence hq
  obtain ⟨a, -, ha⟩ := hf'.2.exists_baseChange (isCoCartesianFibration_catElementsProj p') hq
    (isPullback_elementsPull CatObj.forget L p') sq
  have h := he.areNaturallyEquivalent (p' := SSet.uliftFunctor.{u + 1, u}.map L ≫ p') ⟨he.1, ha⟩
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have h' : AreNaturallyEquivalent p p' := areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp (CatTransfer.isLocalizationAt_uliftMap hL) inferInstance
      (natEquiv_of_areNaturallyEquivalent h))
  obtain ⟨H, h₀, h₁, hH⟩ := h'
  obtain ⟨f, hf, -⟩ := hf'.exists_of_transformation H h₀ h₁ hH
  exact ⟨f, hf⟩

end InfinityCat
