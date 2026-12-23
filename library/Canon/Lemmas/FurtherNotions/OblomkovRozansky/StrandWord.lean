/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing

/-!
# The crossings of a braid and their matrices on `𝒳_2`

The crossings of a braid are the factorizations with the matrices of p. 78 of the source on `𝒳_2`.
So are their products for the words of braids.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso`: the crossings.
* `FurtherNotions.OblomkovRozansky.nonempty_crossingProduct_iso`: the products for words.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization EquivariantFactorization
open OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The crossing of a letter is the factorization of the letter. -/
theorem nonempty_strandCrossing_iso (a : Fin (n - 1) × Bool) :
    Nonempty ((homotopyClass n).obj (strandCrossing a.1 a.2) ≅
      (homotopyClass n).obj (letterFactorization a)) :=
  nonempty_strandImage_letter a.1 a.2 _

/-- The product of the crossings of a word is the factorization of the word. -/
theorem nonempty_crossingProduct_iso : ∀ w : List (Fin (n - 1) × Bool),
    Nonempty ((homotopyClass n).obj (crossingProduct w) ≅
      (homotopyClass n).obj (wordFactorization w))
  | [] => by
    obtain ⟨e⟩ := nonempty_straightStrands_iso n
    have f := twistIso (-(n * (n - 1))) (-0) e
    rw [twist_twist, neg_add_cancel, neg_zero, zero_add] at f
    rw [crossingProduct, degreeShift_obj, neg_zero]
    exact ⟨f ≪≫ ((homotopyClass n).mapIso (twistZero _).iso).symm⟩
  | [a] => nonempty_strandCrossing_iso a
  | a :: b :: w => by
    obtain ⟨e⟩ := nonempty_strandCrossing_iso a
    obtain ⟨f⟩ := nonempty_crossingProduct_iso (b :: w)
    exact ⟨(convolution n).mapIso (e.prod f)⟩

end FurtherNotions.OblomkovRozansky

end
