/-
The base element of the complex of a marked link diagram.
-/
import Canon.KhovanovRozansky.CobordismMap

/-!
# The base element of a marked diagram without markless circles

The maps of births, deaths and saddles are prescribed at every base element: `1` at the crossings
and on the arcs, anything on the circles without marks.  In a matching of a step every component
without crossings is marked, so there are no such circles and the base element is unique; the
prescriptions are therefore one condition on each side, with bystander circles and for every `n`.

## Main results

* `KhovanovRozansky.LinkMarking.existsUnique_isBase`.
* `KhovanovRozansky.DiscMatching.IsMadeBy.existsUnique_isBase`.
-/

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

/-- If every component without crossings is marked, no circle without marks is a tensor factor. -/
theorem LinkMarking.marklessLoops_eq_nil {m : LinkMarking X} (hm : ∀ l, 0 < m.loopMarks l) :
    m.marklessLoops = [] :=
  List.filter_eq_nil_iff.2 fun l _ => by simpa using (hm l).ne'

/-- If every component without crossings is marked, there is exactly one base element. -/
theorem LinkMarking.existsUnique_isBase {m : LinkMarking X} (hm : ∀ l, 0 < m.loopMarks l) :
    ∃! γ : m.Index n, m.IsBase n γ := by
  have hq : IsEmpty (Fin m.marklessLoops.length) := by
    rw [LinkMarking.marklessLoops_eq_nil hm]
    exact Fin.isEmpty'
  refine ⟨fun r => match r with
    | .inl _ => ((false, Sum.inl 0) : Bool × (Fin 2 ⊕ Fin 2))
    | .inr (.inl _) => (0 : Fin 2)
    | .inr (.inr q) => hq.elim q, ⟨fun _ => rfl, fun _ => rfl⟩, fun γ hγ => funext fun r => ?_⟩
  rcases r with c | a | q
  · exact hγ.1 c
  · exact hγ.2 a
  · exact hq.elim q

/-- Across a step the base elements of both marked diagrams are unique. -/
theorem DiscMatching.IsMadeBy.existsUnique_isBase {L : DiscMatching X Y}
    {s : Knot.MovieStep X Y} (h : L.IsMadeBy s) :
    (∃! γ : L.marking.Index n, L.marking.IsBase n γ) ∧
      ∃! γ' : L.marking'.Index n, L.marking'.IsBase n γ' :=
  ⟨LinkMarking.existsUnique_isBase n h.1, LinkMarking.existsUnique_isBase n h.2.1⟩

end KhovanovRozansky
