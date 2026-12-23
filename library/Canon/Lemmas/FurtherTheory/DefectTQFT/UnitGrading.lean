import Canon.Lemmas.TensorCat.Grading

/-!
# The grading by a trivial group

* `FurtherTheory.unitGrading`: every object has the only degree of a trivial group.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u v'

noncomputable section

namespace FurtherTheory

/-- The grading by a trivial group, with all objects in its degree. -/
def unitGrading (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (G : Type v') [Group G] [Subsingleton G] : Grading G C :=
  Grading.ofTensorAdditive (fun _ _ => True) (fun _ _ => trivial)
    (fun hne _ _ _ _ _ => absurd (Subsingleton.elim _ _) hne)
    (fun X => ⟨1, fun _ => 1, fun _ => X,
      { pt := X
        π := fun _ => 𝟙 X
        ι := fun _ => 𝟙 X
        ι_π := fun i j => by
          obtain rfl := Subsingleton.elim i j
          simp },
      fun _ => trivial, ⟨isBilimitOfTotal _ (by simp)⟩, ⟨Iso.refl X⟩⟩)
    (fun _ _ _ _ _ _ => trivial)

end FurtherTheory

end
