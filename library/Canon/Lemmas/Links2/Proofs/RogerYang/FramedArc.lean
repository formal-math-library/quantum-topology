/-
The parametrised arcs of a punctured surface.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Canon.Published2.RogerYang.FramedArc

/-!
# The parametrised arcs of a punctured surface

`Skein.RogerYang.Straighten.IsArcParam V a` lists the conditions on a strip `a` which is a framed
arc between punctures.  These are the conditions that `a` alone is a generalized framed link, the
official definition `Published2.RogerYang.IsFramedArc`.

## Main results

* `Published2.Links.RogerYang.isArcParam_iff`
-/

open Set

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The strips which parametrise a framed arc are the official framed arcs. -/
theorem isArcParam_iff (V : Set Sbar) (a : ℝ × ℝ → Sbar × ℝ) :
    Skein.RogerYang.Straighten.IsArcParam V a ↔ Published2.RogerYang.IsFramedArc V a := by
  refine ⟨fun h => ⟨?_, ?_, fun _ => h.1, fun _ => h.2, fun _ _ p hp q hq e =>
    ⟨Subsingleton.elim _ _, h.3 hp hq e⟩, fun _ => h.4, fun _ => h.5, fun _ => h.6, ?_⟩,
    fun h => h.isArcParam 0⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  · rintro _ ⟨i, _⟩
    exact i.elim0
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, _⟩
    exact i.elim0

end Published2.Links.RogerYang
