/-
The completion of a linear Gray category by summands and by separable monads.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Inclusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Inclusion

/-!
# The completion of a linear Gray category

Summands of 1-morphisms, objects through which separable monads split, and again summands of
1-morphisms, are added to a linear Gray category.

* `FurtherProofs.GrayCategories.completion`: the completion, as a functor.
* `FurtherProofs.GrayCategories.completionInclusion`: the inclusion in the completion.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

/-- The completion of a linear Gray category. -/
def completion : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι :=
  Summand.functor ⋙ Splitting.functor ⋙ Summand.functor

/-- The inclusion of a linear Gray category in its completion. -/
def completionInclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ completion where
  app D := Summand.inclusion.app D ≫ Splitting.inclusion.app (Summand.functor.obj D) ≫
    Summand.inclusion.app (Splitting.functor.obj (Summand.functor.obj D))
  naturality D E Φ := by
    have h₁ := Summand.inclusion.naturality Φ
    have h₂ := Splitting.inclusion.naturality (Summand.functor.map Φ)
    have h₃ := Summand.inclusion.naturality (Splitting.functor.map (Summand.functor.map Φ))
    simp only [Functor.id_map] at h₁ h₂ h₃
    simp only [completion, Functor.id_map, Functor.comp_map, Category.assoc, ← h₃]
    rw [reassoc_of% h₁, reassoc_of% h₂]

end FurtherProofs.GrayCategories
