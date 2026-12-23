import Canon.Lemmas.Tangle.BracketClosure

/-!
# The coefficients of the Kauffman bracket of a tangle diagram

The bracket `TangleB.PD.bracket` of a plane tangle diagram is a combination of the crossingless
pairings of its end points. `TangleB.RawPD.coeffSum` is the coefficient of one pairing, as a sum
over the resolutions of the crossings. It is defined for all codes of diagrams, planar or not, and
for all permutations of the end points. The codes of plane diagrams are the planar ones.

## Main result

* `Published.Links.BracketCoefficient.coeffSum_eq`: for a planar code, the sum is the coefficient in
  the bracket, and vanishes for permutations that are not crossingless pairings.
-/

open TemperleyLiebB TangleB

namespace Published.Links.BracketCoefficient

/-- Let `D` be the code of a plane tangle diagram. The state sum `TangleB.RawPD.coeffSum D ρ` is the
coefficient of the pairing `ρ` in the bracket `TangleB.PD.bracket` of the diagram when `ρ` is a
crossingless pairing of the end points, and zero for every other permutation `ρ` of them. -/
theorem coeffSum_eq {a b : ℕ} (D : RawPD a b) (hD : D.IsPlanar)
    (ρ : Equiv.Perm (Fin a ⊕ Fin b)) :
    D.coeffSum ρ = if h : IsDiagram ⇑ρ then (D.toPD hD).bracket ⟨ρ, h⟩ else 0 := by
  split_ifs with h
  · have e : Function.Involutive.toPerm ⇑ρ h.1 = ρ := Equiv.ext fun _ => rfl
    exact (congrArg D.coeffSum e.symm).trans
      (D.bracket_apply_of_isDiagram hD.isDiagram_partner ⟨ρ, h⟩).symm
  · by_contra h0
    obtain ⟨s, rfl⟩ := D.exists_partnerPerm_eq_of_coeffSum_ne_zero h0
    exact h (hD.isDiagram_partner s)

end Published.Links.BracketCoefficient
