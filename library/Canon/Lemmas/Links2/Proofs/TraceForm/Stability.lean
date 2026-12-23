import Canon.Lemmas.TensorCat.Stability.Core
import Canon.Published2.TraceForm

/-!
# The trace form of the stability estimate

The form `(f, g) ↦ tr (g ≫ f†)` of the stability estimate is formed with any family of traces.  For
the trace of a ribbon structure it is the official trace form with the arguments exchanged: the
official form is linear in its first argument, the other one in its second.

## Main result

* `Published2.Links.TraceForm.traceForm_eq`
-/

universe v u

namespace Published2.Links.TraceForm

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [DaggerCategory C]

/-- The trace form of the stability estimate, `TensorCat.traceForm`, for the trace of the ribbon
structure `θ` is the official trace form, `Published2.TraceForm.traceForm`, with the arguments
exchanged. -/
theorem traceForm_eq (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
    {tr : ∀ X : C, (X ⟶ X) →ₗ[ℂ] ℂ}
    (htr : ∀ (X : C) (f : X ⟶ X), ribbonTrace θ f = tr X f • 𝟙 (𝟙_ C)) {X Y : C} (f g : X ⟶ Y) :
    TensorCat.traceForm tr X Y f g = Published2.TraceForm.traceForm hu θ X Y g f :=
  ((Published2.TraceForm.traceForm_eq_iff hu θ).2
    ((ribbonTrace_comm θ _ g).trans (htr X (g ≫ DaggerCategory.dagger f)))).symm

end Published2.Links.TraceForm
