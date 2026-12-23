import Canon.CharacterVariety.Character
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Cocycle

/-!
# Characters as points

`Canon.CharacterVariety.Tangent.point ρ` is the character of the representation `ρ` in `SL(2, ℂ)`,
as a point of the set of all characters. It is the value at `ρ` of `CharacterVariety.characterMapB`,
the map from representations to characters.

## Main results

* `characterVariety_eq_characterSet`: the two versions of the set of characters are equal.
* `point_eq_characterMapB`: the two versions of the character as a point are equal.
-/

open scoped MatrixGroups

namespace Published3.Links.CharacterPoint

variable (π : Type*) [Group π]

/-- The two versions of the set of characters are the same set of functions. -/
theorem characterVariety_eq_characterSet :
    Canon.CharacterVariety.characterVariety π = CharacterVariety.characterSet π :=
  rfl

variable {π}

/-- The two versions of the map from representations to characters are the same. -/
theorem point_eq_characterMapB (ρ : π →* SL(2, ℂ)) :
    Canon.CharacterVariety.Tangent.point ρ = CharacterVariety.characterMapB ρ :=
  rfl

end Published3.Links.CharacterPoint
