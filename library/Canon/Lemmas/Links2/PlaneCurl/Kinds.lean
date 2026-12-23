import Canon.Lemmas.Links2.PlaneCurl.Turn
import Canon.Published2.PlaneCurl

/-!
# The kinds of a curl

## Main results

* `Published2.PlaneCurl.addsOfKind_iff_isForwardMove`: the four kinds of curls are the four oriented
  forms of the first Reidemeister move.
-/

namespace Published2.PlaneCurl

open Diagram PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n}

/-- **The kinds of curls are the oriented forms of the first Reidemeister move.**  The strand passes
over the crossing first exactly if the loop turns clockwise and the crossing is positive, or it
turns counterclockwise and the crossing is negative. -/
theorem addsOfKind_iff_isForwardMove {ccw positive : Bool} :
    AddsOfKind ccw positive D D' ↔ D.IsForwardMove (.inl (ccw, ccw != positive)) D' := by
  have key : ∀ {p q : Prop}, (ccw = true ↔ q) →
      ((positive = true ↔ (p ↔ ¬ q)) ↔ ((ccw != positive) = true ↔ p)) := by
    intro p q h
    rw [← h]
    by_cases hp : p <;> cases ccw <;> cases positive <;> simp [hp]
  constructor
  · rintro ⟨i, a, b, s, t, ⟨c, r, h⟩, h1, h2⟩
    exact ⟨c, r, i, a, b, s, t, h, h1, (key h1).1 (h2.trans (localWrithe_eq_one_iff h))⟩
  · rintro ⟨c, r, i, a, b, s, t, h, h1, h2⟩
    exact ⟨i, a, b, s, t, ⟨c, r, h⟩, h1, ((key h1).2 h2).trans (localWrithe_eq_one_iff h).symm⟩

end Published2.PlaneCurl
