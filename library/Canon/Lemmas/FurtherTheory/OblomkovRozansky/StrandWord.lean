/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.Basic

/-!
# Words of braids with an added strand

A word of a braid, read in one more generator, is a word of the braid with a straight last strand.

## Main results

* `FurtherTheory.inclSucc_mk`.
-/

open Braid

namespace FurtherTheory

/-- The inclusion that adds a last strand sends the braid of a word to the braid of the same word
in one more generator. -/
theorem inclSucc_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) =
      BraidGroup.mk (n + 1) (FreeGroup.mk
        (w.map fun a => (⟨a.1, a.1.isLt.trans_le (Nat.sub_le n 1)⟩, a.2))) := by
  let f : Fin (n - 1) → Fin (n + 1 - 1) := fun i => ⟨i, i.isLt.trans_le (Nat.sub_le n 1)⟩
  have h : (BraidGroup.inclSucc n).comp (BraidGroup.mk n) =
      (BraidGroup.mk (n + 1)).comp (FreeGroup.map f) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
    exact BraidGroup.lift_σ _ _ _ i
  refine (DFunLike.congr_fun h (FreeGroup.mk w)).trans ?_
  rw [MonoidHom.comp_apply, FreeGroup.map.mk]

end FurtherTheory
