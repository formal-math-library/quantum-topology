import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Published2.TemperleyLieb.CapCup

/-!
# Caps and cups among vertical strands

The proofs put a cap at two neighbouring bottom points of a matching by relabelling the boundary
points; the official cap is the pairing written out, and a cap is inserted below a diagram by
stacking. The two give the same diagrams.

## Main results

* `matchingEquiv_capAt`, `matchingEquiv_cupAt`: the cap and the cup are the official ones.
* `matchingEquiv_insertCap`: inserting a cap is the official insertion.
-/

namespace Published2.Links.TemperleyLieb

open Canon Sum

variable {n m : ℕ}

/-- The places other than those of the cap are counted in the same way. -/
theorem skipEquiv_inr_eq (i : Fin (n + 1)) (j : Fin n) :
    PlanarMatching.skipEquiv i (inr j) = TemperleyLiebB.skipTwo i j :=
  Fin.ext <| by rw [PlanarMatching.skipEquiv_inr, TemperleyLiebB.skipTwo_val]

/-- The cap at two neighbouring places is the official cap. -/
theorem matchingEquiv_capAt (i : Fin (n + 1)) :
    matchingEquiv (n + 2) n (PlanarMatching.capAt i) =
      Published2.TemperleyLieb.capAt i (Nat.le_of_lt_succ i.isLt) := by
  have hi := Nat.le_of_lt_succ i.isLt
  have h (s : Fin 2) := PlanarMatching.insertCap_partner_inl i (PlanarMatching.id n) s
  refine Subtype.ext (funext fun x => ?_)
  rcases x with k | j
  · rcases TemperleyLiebB.eq_or_eq_or_exists_skipTwo hi k with rfl | rfl | ⟨j, rfl⟩
    · exact (h 0).trans (TemperleyLiebB.capAtPartner_inl_left hi).symm
    · exact (h 1).trans (TemperleyLiebB.capAtPartner_inl_right hi).symm
    · rw [matchingEquiv_val, ← skipEquiv_inr_eq, PlanarMatching.capAt_partner_skip,
        skipEquiv_inr_eq]
      exact (TemperleyLiebB.capAtPartner_inl_skipTwo hi j).symm
  · rw [matchingEquiv_val, PlanarMatching.capAt_partner_inr, skipEquiv_inr_eq]
    rfl

/-- The cup at two neighbouring places is the official cup. -/
theorem matchingEquiv_cupAt (i : Fin (n + 1)) :
    matchingEquiv n (n + 2) (PlanarMatching.cupAt i) =
      Published2.TemperleyLieb.cupAt i (Nat.le_of_lt_succ i.isLt) := by
  rw [PlanarMatching.cupAt, matchingEquiv_reflect, matchingEquiv_capAt]
  rfl

/-- Inserting a cap below a matching is the official insertion, which stacks the diagram on a
cap. -/
theorem matchingEquiv_insertCap (i : Fin (n + 1)) (D : PlanarMatching n m) :
    matchingEquiv (n + 2) m (PlanarMatching.insertCap i D) =
      Published2.TemperleyLieb.insertCap i (Nat.le_of_lt_succ i.isLt) (matchingEquiv n m D) := by
  rw [← (PlanarMatching.capAt_comp i D).1, matchingEquiv_comp, matchingEquiv_capAt]
  rfl

end Published2.Links.TemperleyLieb
