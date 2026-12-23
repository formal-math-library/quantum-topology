import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.ChordAction

/-!
# Horizontal chords as tangential derivations

The chord between the strands `i` and `j` gives the tangential derivation
`Canon.TangentialDerivation.chordDerivation i j` of the proofs. For `i ≠ j` its tuple of series is
the official infinitesimal braid `KV.infBraid i j`. For `i = j` the tuple of the proofs is zero and
that of the official version is not, but its tangential derivation is zero as well.

## Main results

* `Published2.Links.KashiwaraVergne.seriesEquiv_coord_chordDerivation`: the tuples agree.
* `Published2.Links.KashiwaraVergne.tupleDer_infBraid_self`: the case of one strand.
-/

namespace Published2.Links.KashiwaraVergne

open Canon.TangentialDerivation

variable {K : Type*} [Field K] {n : ℕ}

/-- The tangential derivation of the chord between two different strands has the tuple of the
official infinitesimal braid. -/
theorem seriesEquiv_coord_chordDerivation {i j : Fin n} (h : i ≠ j) :
    (fun l => seriesEquiv K (Fin n) ((chordDerivation i j).coord l)) = KV.infBraid K n i j := by
  funext l
  rw [coord_chordDerivation h, KV.infBraid]
  split_ifs
  · exact seriesEquiv_var j
  · exact seriesEquiv_var i
  · exact map_zero _

/-- For one strand both tangential derivations are zero. -/
theorem tupleDer_infBraid_self (i : Fin n) : KV.tupleDer (KV.infBraid K n i i) = 0 ∧
    (chordDerivation i i : Canon.TangentialDerivation K n) = 0 := by
  refine ⟨?_, chordDerivation_self i⟩
  have h : KV.tupleDer (KV.infBraid K n i i) = KV.tupleDer (0 : Fin n → KV.Ass K (Fin n)) := by
    refine congrArg KV.Ass.der (funext fun k => ?_)
    simp only [KV.infBraid, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
    split_ifs with hk
    · rw [hk, sub_self]
    · simp
  rw [h, ← zero_smul K (0 : Fin n → KV.Ass K (Fin n)), KV.tupleDer_smul, zero_smul]

end Published2.Links.KashiwaraVergne
