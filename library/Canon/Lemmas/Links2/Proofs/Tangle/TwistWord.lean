import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.TensorCat.RibbonStructure

/-!
# The twist of a word is the twist of a ribbon category

The proofs use the twist of a word of signs, an automorphism of the word in the presented ribbon
category of tangles (`TangleB.RibbonCat.twistWordAut`). This category is a ribbon category, and the
twist of a word is the official twist of an object of a ribbon category
(`TensorCat.RibbonStructure.twistAut`). All objects of the category are words, so the two families
of automorphisms agree for all inputs.

## Main results

* `Published2.Links.Tangle.ribbonStructure`: the ribbon structure.
* `Published2.Links.Tangle.twistWordAut_eq_twistAut`: the twist of a word.
* `Published2.Links.Tangle.ofList_surjective`: every object is a word.
-/

open CategoryTheory TangleB TangleB.RibbonCat

noncomputable section

namespace Published2.Links.Tangle

/-- The presented ribbon category of tangles as a ribbon category. -/
def ribbonStructure : TensorCat.RibbonStructure RibbonCat :=
  ⟨twist, isRibbon_twist⟩

/-- The twist of a word is the twist of the word as an object of the ribbon category. -/
theorem twistWordAut_eq_twistAut (w : List Bool) :
    twistWordAut w = ribbonStructure.twistAut (ofList w) :=
  rfl

/-- Every object of the ribbon category is a word, so every twist is the twist of a word. -/
theorem ofList_surjective : Function.Surjective ofList :=
  fun X => ⟨X, rfl⟩

end Published2.Links.Tangle
