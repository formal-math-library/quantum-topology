/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesApproximation.PlatFormula.StateSum
import Canon.Published.JonesRep.Sectors
import Canon.Published3.JonesApproximation.PathModel

/-!
# The path model in the state sum of a plat closure

The proof of the formula for the Jones polynomial of a plat closure uses the walk that goes to and
fro on the first edge of the line graph, and the product along a braid word of the matrices that the
Kauffman bracket gives to the crossings of its plat closure.  The walk is the one of the published
path model, and the product is the entrywise complex conjugate of the published unitary matrix of
the braid of the word.

## Main results

* `Published3.Links.PathModel.zigzag_eq_platWalk`: the two walks are equal.
* `Published3.Links.PathModel.platWordMatrix_eq_map_star_sector`: the matrix of a word is the
  conjugate of the unitary matrix of its braid.
-/

namespace Published3.Links.PathModel

open Published3.PathModel

/-- The zigzag walk of the proof is the published walk `1, 2, 1, …, 2, 1` of `2n` steps. -/
theorem zigzag_eq_platWalk {r : ℕ} (h : 3 ≤ r) (n : ℕ) :
    JonesApproximation.zigzag r n h = platWalk h n := by
  refine Subtype.ext (funext fun j => Fin.ext ?_)
  show JonesApproximation.zigzagVertex j = ((platWalk h n).1 j : ℕ)
  unfold JonesApproximation.zigzagVertex platWalk
  dsimp only
  split_ifs <;> rfl

/-- The matrix that the proof attaches to a braid word, by the letters of its plat closure, is the
entrywise complex conjugate of the published unitary matrix of the braid of the word. -/
theorem platWordMatrix_eq_map_star_sector (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    JonesApproximation.platWordMatrix r n ℓ w =
      (Published.JonesRep.sector r n ℓ (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
        Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ).map star :=
  JonesApproximation.platWordMatrix_eq_map_star r n ℓ w

end Published3.Links.PathModel
