import Canon.Lemmas.Tangle.BracketClosure
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Published.Tangle.EmptyDiagram

/-!
# The empty tangle diagram

The Temperley–Lieb diagrams `TemperleyLiebB.Diagram a b` are the codes `TangleB.PD a b` of tangle
diagrams without crossings and without circles. The Temperley–Lieb diagram without points,
`TangleB.RawPD.emptyDiagram`, is the code `Published.Tangle.emptyDiagram` of the empty tangle.

## Main results

* `Published.Links.EmptyTangle.flatEquiv`: Temperley–Lieb diagrams as codes of tangle diagrams.
* `Published.Links.EmptyTangle.flatEquiv_emptyDiagram`: the empty diagram.
-/

namespace Published.Links.EmptyTangle

open TemperleyLiebB

/-- The Temperley–Lieb diagrams are the codes of tangle diagrams without crossings and without
circles: the arcs are the same. -/
def flatEquiv (a b : ℕ) :
    Diagram a b ≃ {D : TangleB.PD a b // D.numCrossings = 0 ∧ D.loops = 0} where
  toFun d := ⟨{
    numCrossings := 0
    edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (d.1 p)
    edge_edge := by
      rintro (x | p)
      · exact x.1.elim0
      · exact congrArg Sum.inr (d.2.1 p)
    edge_ne := by
      rintro (x | p)
      · exact x.1.elim0
      · exact fun h => d.2.2.1 p (Sum.inr_injective h)
    oddOver := fun c => c.elim0
    loops := 0
    planar := TangleB.PD.isPlanar_of_isDiagram d.2 }, rfl, rfl⟩
  invFun D := ⟨D.1.partner fun _ => false, D.1.partner_isDiagram _⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨n, edge, h1, h2, front, l, hp⟩, hn, hl⟩
    change n = 0 at hn
    change l = 0 at hl
    subst hn hl
    refine Subtype.ext ?_
    simp only [TangleB.PD.mk.injEq, heq_eq_eq, true_and, and_true]
    refine ⟨funext ?_, funext fun c => c.elim0⟩
    rintro (x | p)
    · exact x.1.elim0
    · change Sum.inr (Sum.elim (fun _ => p) id (edge (Sum.inr p))) = edge (Sum.inr p)
      rcases edge (Sum.inr p) with x | q
      · exact x.1.elim0
      · rfl

/-- **The empty tangle diagram**: the Temperley–Lieb diagram `TangleB.RawPD.emptyDiagram` without
points has the code `Published.Tangle.emptyDiagram`. -/
theorem flatEquiv_emptyDiagram :
    (flatEquiv 0 0 TangleB.RawPD.emptyDiagram).1 = Published.Tangle.emptyDiagram := by
  have h : TangleB.RawPD.emptyDiagram =
      (flatEquiv 0 0).symm ⟨Published.Tangle.emptyDiagram, rfl, rfl⟩ :=
    Subtype.ext (funext fun x => isEmptyElim x)
  rw [h, Equiv.apply_symm_apply]

end Published.Links.EmptyTangle
