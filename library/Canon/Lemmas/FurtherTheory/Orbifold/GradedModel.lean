/-
Lines graded by the integers modulo two, with an odd line of dimension `-1`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupModel
import Canon.Lemmas.FurtherTheory.Orbifold.SignedModel

/-!
# Graded lines with an odd line of dimension `-1`

The algebra and the bimodule of `DefectTQFT.RelationModel.twoDatum` with other maps: an odd sheet has
the weight `i`, so that the three sheets at a line have different weights.

* `FurtherTheory.SignedModel.oddPsi`, `oddAlpha`, `oddAlphaBar`: the maps.
-/

noncomputable section

namespace FurtherTheory.SignedModel

open CategoryTheory MonoidalCategory
open DefectTQFT.RelationModel

/-- The degree `a` as an exponent of the imaginary unit. -/
def expo (a : Fin 2) : ZMod 4 := (a : ℕ)

/-- The weight of a sheet with the label `a` is `i ^ a`. -/
def oddPsi : twoAlg ≅ twoAlg where
  hom := signed fun a : Fin 2 => {(a, expo a)}
  inv := signed fun a : Fin 2 => {(a, -expo a)}
  hom_inv_id := eq_of_isSigned ((isSigned_signed _).comp (isSigned_signed _)) (isSigned_id _)
    (by decide +kernel)
  inv_hom_id := eq_of_isSigned ((isSigned_signed _).comp (isSigned_signed _)) (isSigned_id _)
    (by decide +kernel)

/-- `α` sends `(a, b + c), (b, c)` to `(-1) ^ b` times `(a + b, c), (a, b)`. -/
def oddAlpha : twoLine ⊗ twoLine ⟶ twoLine ⊗ twoLine :=
  signed fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.2 = p.2.1 + p.2.2 then {(((p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1)), 2 * expo p.2.1)}
    else 0

/-- `ᾱ` sends `(a + b, c), (a, b)` to `(-1) ^ (a + b + c)` times `(a, b + c), (b, c)`. -/
def oddAlphaBar : twoLine ⊗ twoLine ⟶ twoLine ⊗ twoLine :=
  signed fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.1 = p.2.1 + p.2.2 then
      {(((p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)), 2 * expo (p.1.1 + p.1.2))}
    else 0

end FurtherTheory.SignedModel

end
