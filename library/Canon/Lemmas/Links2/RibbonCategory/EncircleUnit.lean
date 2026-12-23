import Canon.Lemmas.Pivotal.Ribbon
import Canon.Published2.RibbonCategory.Encircle

/-!
# A loop around the unit object

A loop of a ribbon category around a strand coloured by the unit object is a free loop.
-/

namespace Published2.Links.RibbonCategory

universe v u

open CategoryTheory MonoidalCategory TensorCat ModifiedTrace Published2.RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A loop with a coupon around the unit object is the trace of the coupon. -/
theorem encircle_unit (θ : 𝟭 C ≅ 𝟭 C) {W : C} (f : W ⟶ W) :
    encircle θ f (𝟙_ C) = ribbonTrace θ f := by
  have h : 𝟙_ C ◁ f ≫ (β_ (𝟙_ C) W).hom ≫ (β_ W (𝟙_ C)).hom = (λ_ W).hom ≫ f ≫ (λ_ W).inv := by
    simp
  have h' : ribbonTrace θ f = η_ W Wᘁ ≫ f ▷ Wᘁ ≫ twistedEvaluation θ W := by
    rw [ribbonTrace_eq_braiding_comp_evaluation]
    simp [twistedEvaluation]
  rw [encircle, h, h']
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ η_ W Wᘁ ≫ f ▷ Wᘁ ≫ twistedEvaluation θ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      monoidal

end Published2.Links.RibbonCategory
