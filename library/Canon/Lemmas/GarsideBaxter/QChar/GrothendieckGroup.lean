/-
The Grothendieck group of category `O` as the group of formal sums of ℓ-weights.
-/
import Canon.Lemmas.GarsideBaxter.QChar.DirectSum

/-!
# The Grothendieck group of category `O`

The classes of the objects of category `O`, as functions of the highest ℓ-weights of their simple
subquotients, generate the additive group of the ring `ℰ_ℓ`.

## Main results

* `GarsideBaxter.QChar.grothendieckGroup_eq_lCharacterGroup`
-/

namespace GarsideBaxter.QChar

open QuantumGroup GarsideBaxter.Borel

/-- **The Grothendieck group of category `O` is the additive group of `ℰ_ℓ`**, a simple object
standing for its highest ℓ-weight. -/
theorem grothendieckGroup_eq_lCharacterGroup {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) : grothendieckGroup C q = lCharacterGroup C q :=
  le_antisymm (grothendieckGroup_le_lCharacterGroup hC hind hq)
    (lCharacterGroup_le_grothendieckGroup hC hind hq)

end GarsideBaxter.QChar
