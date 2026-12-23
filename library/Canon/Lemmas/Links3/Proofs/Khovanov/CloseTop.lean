import Canon.Lemmas.Khovanov.ArcAlgebra.MiddleMatching
import Canon.Lemmas.Links3.Khovanov.ClosedArcs
import Canon.Published3.Khovanov.CloseTop

/-!
# Closing a resolution from above

The matching of the bottom end points that the proofs about arc algebras attach to a resolution
closed from above is the official one: both join two points exactly when one curve passes through
them.

## Main results

* `Published3.Links.CloseTop.middleMatching_eq`
-/

namespace Published3.Links.CloseTop

/-- The two matchings of the bottom end points are equal, for every diagram, resolution and matching
of the top end points. -/
theorem middleMatching_eq {m n : ℕ} (D : TangleB.PD (2 * n) (2 * m)) (s : D.State)
    (e : KhovanovArc.Matching m) :
    KhovanovArc.middleMatching D s e = Khovanov.closeTop D s e := by
  refine Subtype.ext (funext fun p => ?_)
  rcases p with p | i
  · exact p.elim0
  · rw [KhovanovArc.Matching.apply_inr]
    exact (congrArg Sum.swap ((Khovanov.stack_flipPartner_eq_iff D s e i _).2
      ⟨KhovanovArc.Matching.partner_ne _ i,
        (KhovanovArc.circleSetoid_bottom_iff D s e i _).2 (Or.inr rfl)⟩)).symm

end Published3.Links.CloseTop
