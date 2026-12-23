import Canon.Lemmas.Tangle.BracketClosure
import Canon.Published.TemperleyLieb.PlaitMatching

/-!
# The plait matching and the row of cups

The pairings `TangleB.RawPD.Matching N` of `2 * N` points on a line may have crossings. Those
without crossings are the crossingless matchings `KhovanovArc.Matching N`. The pairing of the
points in consecutive pairs, `TangleB.RawPD.Matching.cups N`, is the plait matching
`Published.TemperleyLieb.plaitMatching N`.

## Main results

* `Published.Links.PlaitMatching.matchingEquiv`: the crossingless matchings are the pairings
  without crossings.
* `Published.Links.PlaitMatching.matchingEquiv_plaitMatching`: the plait matching is the row of
  cups.
-/

namespace Published.Links.PlaitMatching

open TemperleyLiebB

/-- The crossingless matchings `KhovanovArc.Matching N` of `2 * N` points are the pairings
`TangleB.RawPD.Matching N` of these points without crossings. The points lie on the top line for
the former and on the bottom line for the latter. -/
def matchingEquiv (N : ℕ) :
    KhovanovArc.Matching N ≃ {κ : TangleB.RawPD.Matching N // IsDiagram ⇑κ.1} where
  toFun a := ⟨⟨Function.Involutive.toPerm (Diagram.flip a).1 (Diagram.flip a).2.1,
    (Diagram.flip a).2.1, (Diagram.flip a).2.2.1⟩, (Diagram.flip a).2⟩
  invFun κ := Diagram.flip ⟨κ.1.1, κ.2⟩
  left_inv a := Subtype.ext (funext fun x => by simp [Diagram.flip, flipPartner])
  right_inv κ := Subtype.ext (Subtype.ext (Equiv.ext fun x => by simp [Diagram.flip, flipPartner]))

/-- Under `matchingEquiv` the partner of a point is the same point for both pairings. -/
theorem matchingEquiv_apply {N : ℕ} (a : KhovanovArc.Matching N) (i : Fin (2 * N)) :
    (matchingEquiv N a).1.1 (Sum.inl i) = Sum.inl (a.partner i) :=
  congrArg Sum.swap (a.apply_inr i)

/-- **The plait matching**: the crossingless matching `Published.TemperleyLieb.plaitMatching N` is
the pairing `TangleB.RawPD.Matching.cups N` of `2 * N` points in consecutive pairs. -/
theorem matchingEquiv_plaitMatching (N : ℕ) :
    (matchingEquiv N (Published.TemperleyLieb.plaitMatching N)).1 =
      TangleB.RawPD.Matching.cups N := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  rcases x with i | i
  · refine congrArg Sum.inl (Fin.ext ?_)
    change (Published.TemperleyLieb.plaitPartner N i).val = (cupsFun N i).val
    unfold Published.TemperleyLieb.plaitPartner cupsFun
    split_ifs <;> rfl
  · exact i.elim0

end Published.Links.PlaitMatching
