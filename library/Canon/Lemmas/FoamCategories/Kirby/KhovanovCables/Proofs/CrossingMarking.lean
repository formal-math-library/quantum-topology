/-
Markings of a framed link right after crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CrossedMarks
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CrossingExits

/-!
# Marked points after crossings

A way once around a component can begin at any of its segments, so the marked points of a framed
link may be taken right after a crossing, on every component that has one.

## Main results

* `FoamCat.StrandParameters.exists_marking`: such a marking.
-/

open Diagram

noncomputable section

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}

/-- **The marked points may be taken right after crossings**, on every component that has one. -/
theorem StrandParameters.exists_marking (S : StrandParameters T D δ) : ∃ M : TangleMarking T,
    ∀ i j a b, D.IsCrossingParam i j a b → ∃ a', IsExit S i a' (M.point i) := by
  obtain ⟨M, hM⟩ := T.exists_marking_crossing
  refine ⟨M, fun i j a b h => ?_⟩
  obtain ⟨c, ⟨p, x, y, o, q, i₁, hc, hx, ha⟩, -⟩ := S.existsUnique i j a b h
  obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing c p x y o q hc
  obtain rfl : i₁ = k := Option.some_injective _ (hx.symm.trans hk)
  have hi : x.1 = some i ∨ y.1 = some i := by
    rcases D.no_triple ha.symm hcr.1 with h' | h' | h'
    · exact Or.inl (h'.1 ▸ hx)
    · exact absurd h' hcr.2
    · exact Or.inr (h'.1 ▸ hk')
  obtain ⟨c', p', q', x', y', o', hc', h' | h'⟩ :=
    hM i _ x y o (List.mem_of_getElem? hc) rfl hi
  · exact ⟨_, c', p', q', x', y', o', hc', Or.inl ⟨h'.1, rfl, h'.2⟩⟩
  · exact ⟨_, c', p', q', x', y', o', hc', Or.inr ⟨h'.1, rfl, h'.2⟩⟩

end FoamCat

end
