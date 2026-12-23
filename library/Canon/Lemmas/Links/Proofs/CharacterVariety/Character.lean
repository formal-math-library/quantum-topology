import Canon.CharacterVariety.Character
import Canon.Other.Proofs.CharacterVariety.Basic

/-!
# Characters and trace functions of `SL₂`-representations

`CharacterVariety.character` is the character of a representation of a group in `SL₂(ℂ)`, and
`Canon.CharacterVariety.character` that of a representation in `SL₂` of any commutative ring. Over
the complex numbers they are equal, so the sets of characters, the trace functions on them and the
rings that these generate are equal too. Over another ring `R`, every ring homomorphism from `R` to
the complex numbers takes the second character to the first one, of the representation obtained by
applying the homomorphism to the matrices.

## Main results

* `Published.Links.CharacterVariety.character_eq`: the characters agree over `ℂ`.
* `Published.Links.CharacterVariety.map_character`: the characters over other rings.
* `Published.Links.CharacterVariety.traceFunction_eq`: the trace functions agree.
-/

open scoped MatrixGroups

namespace Published.Links.CharacterVariety

variable {G : Type*} [Group G]

/-- `Canon.CharacterVariety.character` agrees with `CharacterVariety.character`: they give every
representation of a group in `SL₂(ℂ)` the same character. -/
theorem character_eq (ρ : G →* SL(2, ℂ)) :
    Canon.CharacterVariety.character ρ = _root_.CharacterVariety.character ρ :=
  rfl

/-- A representation over a commutative ring `R` has the character `Canon.CharacterVariety.character`
with values in `R`. A ring homomorphism from `R` to the complex numbers takes its values to those of
`CharacterVariety.character`, for the complex representation that it induces. -/
theorem map_character {R : Type*} [CommRing R] (f : R →+* ℂ) (ρ : G →* SL(2, R)) (g : G) :
    f (Canon.CharacterVariety.character ρ g) =
      _root_.CharacterVariety.character ((Matrix.SpecialLinearGroup.map f).comp ρ) g :=
  AddMonoidHom.map_trace f (ρ g).1

/-- The two sets of characters of a group in `SL₂(ℂ)` are equal. -/
theorem characterVariety_eq :
    Canon.CharacterVariety.characterVariety G = _root_.CharacterVariety.characterSet G :=
  rfl

/-- `Canon.CharacterVariety.traceFunction` agrees with `CharacterVariety.traceFunction`: every
element of a group has the same trace function on the set of characters. -/
theorem traceFunction_eq (g : G) :
    Canon.CharacterVariety.traceFunction G g = _root_.CharacterVariety.traceFunction g :=
  rfl

/-- The trace functions generate the same ring of functions on the set of characters. -/
theorem coordinateRing_eq :
    Canon.CharacterVariety.coordinateRing G = _root_.CharacterVariety.characterCoordinateRing G :=
  rfl

end Published.Links.CharacterVariety
