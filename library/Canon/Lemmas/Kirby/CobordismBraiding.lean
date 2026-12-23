/-
The braiding of the category of relative cobordisms.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor

/-!
# The braiding of relative cobordisms

The braiding of two surfaces is the one class of relative cobordisms that two identity cobordisms
form when they cross each other.

## Main results

* `Kirby.eq_braiding_iff`
-/

open CategoryTheory MonoidalCategory

namespace Kirby

/-- **The braiding of relative cobordisms** is the class of two identity cobordisms that cross each
other, the first passing in front. -/
theorem eq_braiding_iff {X Y : CobordismCat} {c : X ⊗ Y ⟶ Y ⊗ X} :
    c = (cobordismBraided.braiding X Y).hom ↔ FurtherTheory.IsCobordismBraiding X Y c :=
  ⟨fun h => h ▸ isCobordismBraiding_exchangeCobordism X Y, fun h =>
    (existsUnique_crossing X Y).unique h (isCobordismBraiding_exchangeCobordism X Y)⟩

end Kirby
