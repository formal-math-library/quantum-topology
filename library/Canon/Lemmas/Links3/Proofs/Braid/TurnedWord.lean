import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.GarsideValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.StateSum
import Canon.Published3.Braid.GarsideFlip

/-!
# Braid words read from the other side

A proof about the coloured Alexander invariant turns a braid word round: it replaces every generator
by the one that stands equally far from the other end, with the same sign. On braids this is the
official symmetry `Published3.garsideFlip`, the conjugation by the half twist of all strands.

## Main results

* `Published3.Links.ofWord_turnedWord`
-/

namespace Published3.Links

/-- **Turned braid words.** Identify the official braid group with that of the proof by matching the
generators. For every braid word `w`, the braid of the turned word is the image of the braid of `w`
under the official symmetry given by the half twist. -/
theorem ofWord_turnedWord {n : ℕ} (w : Canon.BraidWord (n + 1)) :
    Canon.BraidGroup.ofWord (Canon.ADO.turnedWord w) =
      Bridge.Braid.groupEquiv (n + 1) (garsideFlip (n + 1)
        ((Bridge.Braid.groupEquiv (n + 1)).symm (Canon.BraidGroup.ofWord w))) := by
  induction w with
  | nil => simp only [Canon.ADO.turnedWord, List.map_nil, Canon.BraidGroup.ofWord_nil, map_one]
  | cons l w ih =>
    have hσ (i : Fin (n + 1 - 1)) : Bridge.Braid.groupEquiv (n + 1) (garsideFlip (n + 1)
        ((Bridge.Braid.groupEquiv (n + 1)).symm (Canon.BraidGroup.σ i))) =
          Canon.BraidGroup.σ i.rev := by
      rw [Bridge.Braid.groupEquiv_symm_σ, garsideFlip, MulAut.conj_apply, inv_inv,
        Braid.garside_inv_mul_σ_mul_garside, Bridge.Braid.groupEquiv_σ]
    rw [Canon.BraidGroup.ofWord_cons, map_mul, map_mul, map_mul, ← ih]
    refine (Canon.BraidGroup.ofWord_cons (n := n + 1) (l.1.rev, l.2) _).trans ?_
    congr 1
    obtain ⟨i, _ | _⟩ := l
    · simp only [cond_false, map_inv, hσ]
    · exact (hσ i).symm

end Published3.Links
