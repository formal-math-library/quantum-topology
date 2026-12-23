import Canon.Lemmas.InfinityCat.NerveLeftFibration

/-!
# Nerves of categories of arrows out of an object

## Main results

* `InfinityCat.leftFibrations_nerveMap_under`: the arrows out of an object form a left fibration.
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- The arrows out of an object form a left fibration over the category. -/
theorem leftFibrations_nerveMap_under {C : Type (u + 1)} [Category.{u} C] (x : C) :
    leftFibrations (nerveMap (Under.forget x)) := by
  refine leftFibrations_nerveMap_of_existsUnique (Under.forget x) (fun a S f => ?_)
    fun {a b} φ c g (w : b.right ⟶ c.right) (h : φ.right ≫ w = g.right) => ?_
  · let φ : a ⟶ Under.mk (a.hom ≫ f) := Under.homMk f rfl
    exact ⟨_, φ, IsHomLift.map (Under.forget x) φ⟩
  · refine ⟨Under.homMk w ?_, ⟨rfl, Under.UnderMorphism.ext h⟩, fun χ hχ =>
      Under.UnderMorphism.ext hχ.1⟩
    rw [← Under.w φ, Category.assoc, h, Under.w]

end InfinityCat
