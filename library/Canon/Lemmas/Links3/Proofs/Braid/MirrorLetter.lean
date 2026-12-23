import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.Generators
import Canon.Other.Proofs.Lemmas.Braid.Closure.WordSide
import Canon.Published3.Braid.GarsideFlip

/-!
# The symmetry of the braid group on letters: two versions that agree

A proof in the library replaces every letter of a braid word by the letter of the same sign counted
from the other end, `Canon.BraidWord.mirrorLetter`. On braids this is the official symmetry
`Published3.garsideFlip`, the conjugation by the half twist.

## Main results

In the namespace `Published3.Links.MirrorLetter`:

* `groupEquiv_garsideFlip_ofWord`: the two agree on the braid of every word.
* `groupEquiv_garsideFlip_letter_iff`: they agree on letters, and the image letter is determined.
-/

open Bridge.Braid Canon.BraidGroup

namespace Published3.Links.MirrorLetter

variable {n : ℕ}

/-- The image of a generator under the official symmetry. -/
private theorem garsideFlip_σ (i : Fin (n - 1)) :
    garsideFlip n (Braid.BraidGroup.σ i) = Braid.BraidGroup.σ i.rev := by
  rw [garsideFlip, MulAut.conj_apply, inv_inv, Braid.garside_inv_mul_σ_mul_garside]

/-- **Mirrored letters.** The official symmetry sends the braid of a word to the braid of the word
whose letters are the mirrored ones. -/
theorem groupEquiv_garsideFlip_ofWord (w : Canon.BraidWord n) :
    groupEquiv n (garsideFlip n ((groupEquiv n).symm (ofWord w))) =
      ofWord (n := n) (w.map Canon.BraidWord.mirrorLetter) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨i, _ | _⟩ := x <;>
      simp [map_mul, ih, garsideFlip_σ, Canon.BraidWord.mirrorLetter]

/-- Different letters give different braids. -/
private theorem ofWord_letter_injective {x y : Fin (n - 1) × Bool}
    (h : ofWord (n := n) [x] = ofWord [y]) : x = y := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  replace h := congrArg (groupEquiv n).symm h
  have he := congrArg (fun g => Multiplicative.toAdd (Braid.BraidGroup.exponentSum n g)) h
  cases a <;> cases b <;> simp at h he ⊢
  · exact Braid.BraidGroup.σ_injective n h
  · exact Braid.BraidGroup.σ_injective n h

/-- A letter is the mirrored one of `x` if and only if its braid is the image of the braid of `x`
under the official symmetry. -/
theorem groupEquiv_garsideFlip_letter_iff (x y : Fin (n - 1) × Bool) :
    groupEquiv n (garsideFlip n ((groupEquiv n).symm (ofWord [x]))) = ofWord [y] ↔
      y = Canon.BraidWord.mirrorLetter x := by
  rw [groupEquiv_garsideFlip_ofWord]
  exact ⟨fun h => (ofWord_letter_injective h).symm, fun h => by rw [h]; rfl⟩

end Published3.Links.MirrorLetter
