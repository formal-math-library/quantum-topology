/-
The braiding of the category of handlebodies is determined by one crossing.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.CategoryTheory.GeneratedBraiding

/-!
# The braiding of the category of handlebodies

## Main results

* `Kirby.HandlebodyCat.eq_braidedCategory_iff`: the braiding is the only one which crosses two
  handles as the crossing diagram prescribes.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

/-- The objects are the tensor powers of the object of genus one. -/
theorem prop_of_one {P : ObjectProperty HandlebodyCat} [P.IsMonoidal] (h : P one)
    (X : HandlebodyCat) : P X := by
  obtain ⟨g⟩ := X
  induction g with
  | zero => exact P.prop_unit
  | succ g ih => exact P.prop_tensor ih h

/-- **The braiding of the category of handlebodies** is the only one that crosses two handles as the
crossing diagram prescribes, closed off by the identity diagram; the other braiding isomorphisms
follow. -/
theorem eq_braidedCategory_iff (B : BraidedCategory HandlebodyCat) :
    B = HandlebodyCat.braidedCategory ↔
      tangle (B.braiding one one).hom = idClass 2 ≫ braidClass 1 1 := by
  refine (BraidedCategory.eq_iff_of_generator B _ fun P _ _ => prop_of_one).trans ?_
  exact ⟨fun h => h ▸ rfl, fun h => hom_ext h⟩

end Kirby.HandlebodyCat
