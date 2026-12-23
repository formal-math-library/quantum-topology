import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.TemperleyLieb.EnvelopeFusion
import Canon.TemperleyLieb.FusionCategory

/-!
# Tensoring with a fixed object in the Temperley–Lieb fusion categories

The Temperley–Lieb fusion category `TemperleyLiebB.fusionCat A` is the idempotent completion of the
Temperley–Lieb category with direct sums added, modulo its negligible morphisms. It contains the
idempotent completion modulo its negligible morphisms as a full subcategory. On this subcategory
the functors `TemperleyLiebB.fusionLeft` and `TemperleyLiebB.fusionRight`, which place diagrams
beside a fixed object `X`, are the functors `X ⊗ -` and `- ⊗ X` of the fusion category.

## Main results

* `Published.Links.FusionProduct.nonempty_fusionLeft_iso`: tensoring with an object on the left.
* `Published.Links.FusionProduct.nonempty_fusionRight_iso`: tensoring with an object on the right.

The isomorphisms exist over every field and for every loop value
(`Published.Links.FusionProduct.fusionLeftIso`, `Published.Links.FusionProduct.fusionRightIso`).
-/

universe u

open CategoryTheory MonoidalCategory TemperleyLiebB

namespace Published.Links.FusionProduct

section Field

variable (k : Type u) [Field k] (δ : k)

/-- The idempotent completion of the Temperley–Lieb category modulo its negligible morphisms is a
full subcategory of the category in which direct sums have been added as well. An object goes to
the family with that one member. -/
noncomputable def inclusion :
    Quotient (karoubiNegligibleRel k δ) ⥤ (fusionCat.negligible k δ).Quotient :=
  envelopeComparison _ fun F => forall_sum_markovTrace_comp_eq_zero_iff F

noncomputable instance : (envelopeFunctor (fusionCat.negligible k δ)).Monoidal :=
  letI := Mat_.embeddingFunctorMonoidal (C := Idempotents.Karoubi (TLCat k δ))
  inferInstanceAs (Mat_.embedding _ ⋙ (fusionCat.negligible k δ).quotientFunctor).Monoidal

variable {k δ} (X : Quotient (karoubiNegligibleRel k δ))

/-- The inclusion takes the functor that places `X` on the left to `X ⊗ -`. -/
noncomputable def fusionLeftIso :
    fusionLeft X.as ⋙ inclusion k δ ≅ inclusion k δ ⋙ tensorLeft ((inclusion k δ).obj X) :=
  Quotient.natIsoLift _
    (Functor.Monoidal.commTensorLeft (envelopeFunctor (fusionCat.negligible k δ)) X.as).symm

/-- The inclusion takes the functor that places `X` on the right to `- ⊗ X`. -/
noncomputable def fusionRightIso :
    fusionRight X.as ⋙ inclusion k δ ≅ inclusion k δ ⋙ tensorRight ((inclusion k δ).obj X) :=
  Quotient.natIsoLift _
    (Functor.Monoidal.commTensorRight (envelopeFunctor (fusionCat.negligible k δ)) X.as).symm

end Field

variable (A : ℂ)

/-- The inclusion of the idempotent completion modulo its negligible morphisms in the Temperley–Lieb
fusion category. -/
noncomputable def fusionInclusion :
    Quotient (karoubiNegligibleRel ℂ (fusionCat.loopValue A)) ⥤ fusionCat A :=
  inclusion ℂ (fusionCat.loopValue A)

instance : (fusionInclusion A).Full :=
  envelopeComparison_full (fusionCat.negligible _ _) fun F =>
    forall_sum_markovTrace_comp_eq_zero_iff F

instance : (fusionInclusion A).Faithful :=
  envelopeComparison_faithful (fusionCat.negligible _ _) fun F =>
    forall_sum_markovTrace_comp_eq_zero_iff F

variable {A} (X : Quotient (karoubiNegligibleRel ℂ (fusionCat.loopValue A)))

/-- **Tensoring on the left.** The functor `TemperleyLiebB.fusionLeft` of an object `X` is the
functor `X ⊗ -` of the Temperley–Lieb fusion category `TemperleyLiebB.fusionCat`, on the full
subcategory on which it is defined. -/
theorem nonempty_fusionLeft_iso :
    Nonempty (fusionLeft X.as ⋙ fusionInclusion A ≅
      fusionInclusion A ⋙ tensorLeft ((fusionInclusion A).obj X)) :=
  ⟨fusionLeftIso X⟩

/-- **Tensoring on the right.** The functor `TemperleyLiebB.fusionRight` of an object `X` is the
functor `- ⊗ X` of the Temperley–Lieb fusion category `TemperleyLiebB.fusionCat`, on the full
subcategory on which it is defined. -/
theorem nonempty_fusionRight_iso :
    Nonempty (fusionRight X.as ⋙ fusionInclusion A ≅
      fusionInclusion A ⋙ tensorRight ((fusionInclusion A).obj X)) :=
  ⟨fusionRightIso X⟩

end Published.Links.FusionProduct
