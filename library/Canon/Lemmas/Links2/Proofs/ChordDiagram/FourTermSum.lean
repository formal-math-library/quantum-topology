import Canon.Lemmas.Links2.Proofs.ChordDiagram.ChordWord
import Canon.Other.Proofs.FiniteType.ChordSpace

/-!
# The four-term sum of a configuration

A configuration of the four-term relation gives an alternating sum of four chord diagrams. The
proofs take the diagrams with the free end after an end of the fixed chord minus those with the free
end before it. The official sum has the opposite signs, and it is a sum of words.

## Main results

* `Published2.Links.ChordWord.mapDomain_relator`: on every skeleton the sum of the diagrams that
  the official words draw is the negative of the sum of the proofs.
-/

namespace Published2.Links.ChordWord

variable (R : Type*) [CommRing R] {X : Canon.FiniteType.Skeleton} {n : ℕ}

/-- **The four-term sums agree up to sign**: the official sum of the words of a configuration, read
as a sum of the chord diagrams that they draw, is the negative of the sum of the proofs. -/
theorem mapDomain_relator (T : Canon.FiniteType.FourTermData X n) :
    ((fourTermEquiv X n T).relator R).mapDomain
        (fun w => Canon.FiniteType.ChordDiagram.mk ((wordEquiv X (Fin n)).symm w)) =
      -Canon.FiniteType.fourTerm R T := by
  have h : ∀ c i hi, Canon.FiniteType.ChordDiagram.mk ((wordEquiv X (Fin n)).symm
      ((fourTermEquiv X n T).insert c ⟨i, hi⟩)) =
      .mk (T.insertWord c.swap i (Nat.le_of_lt_succ hi)) := fun c i hi => congrArg _ <|
    (Equiv.symm_apply_eq _).2 <| match c with
      | .inl c => (wordEquiv_insertWord T (.inr c) i (Nat.le_of_lt_succ hi)).symm
      | .inr c => (wordEquiv_insertWord T (.inl c) i (Nat.le_of_lt_succ hi)).symm
  rw [Canon.FiniteType.fourTerm, Canon.FiniteType.FourTermData.fixedEnds, Finset.sum_filter,
    Fintype.sum_sigma, ← (Equiv.sumComm _ _).sum_comp, ← Finset.sum_neg_distrib,
    FourTermData.relator, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_neg_distrib, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Finsupp.mapDomain _ (if (T.word c.swap).get i = T.fixedChord then _ else 0) =
    -if (T.word c.swap).get i = T.fixedChord then _ else 0
  split_ifs
  · rw [neg_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact congrArg₂ (fun D D' => Finsupp.single D 1 - Finsupp.single D' 1) (h c _ _) (h c _ _)
  · rw [Finsupp.mapDomain_zero, neg_zero]

end Published2.Links.ChordWord
