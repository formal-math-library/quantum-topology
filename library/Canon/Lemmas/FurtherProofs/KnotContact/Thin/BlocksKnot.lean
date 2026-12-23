/-
Thin closures of braid words.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksClosure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Closure

/-!
# Thin closures

A thin knot whose strands follow the letters of some blocks, up to a homotopy, is a closure of the
braid of the letters.

## Main results

* `KnotContact.Thin.Blocks.isClosure_of_isKnot`
-/

namespace KnotContact.Thin.Blocks

open Braid

variable {n : ℕ}

/-- **Thin closures.** -/
theorem isClosure_of_isKnot (β : Blocks n) {δ : ℝ} (hδ : δ ∈ Set.Icc (1 / 2) (3 / 2))
    (hβ : ∀ i j, (β.slot β.length).SameCycle i j) {r z : Fin n → ℝ → ℝ}
    (h : ConfHomotopic (β.slot β.length) (β.radius δ) (β.height δ) r z) {ε : ℝ} (hε : 0 < ε)
    {K : SpaceKnot} (hK : IsKnot r z ε K) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) K := by
  obtain ⟨L, hL⟩ := exists_knot (β.isConfLoop hδ) hβ hK.choose
  obtain ⟨w, L', hw, hL', hi⟩ := β.isClosure hδ hβ ⟨_, hL⟩
  exact ⟨w, L', hw, hL', hi.trans (hK.isotopicB h hβ hε ⟨_, hL⟩).symm⟩

end KnotContact.Thin.Blocks
