import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.ConeLeg.Proofs.JoinSlice

/-!
# The limits of a diagram and the final objects of its slice

The limits `InfinityCat.DiagramLimit p` of a diagram `p : K ⟶ X` in an ∞-category are the final
objects of the slice `X_{/p}`, whose `n`-simplices are the maps `Δ[n] ⋆ K ⟶ X` that are `p` on `K`
(Lurie, *Higher topos theory*, Definition 1.2.13.4).

## Main results

* `SSet.diagramLimit_iff_trivialFibrations`: the comparison.
-/

universe u

open CategoryTheory Simplicial
open ComparisonTheorems.ColimitSlice FurtherNotions InfinityCat

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X]

/-- **Limits are the final objects of the join slice.**  Let `p : K ⟶ X` be a diagram in an
∞-category.  Every final object `v` of the slice `X_{/p}` gives a limit of `p`, the cone that `v`
is, and every limit of `p` is equivalent to one of these.  Final means, as in the source, that the
projection `(X_{/p})_{/v} ⟶ X_{/p}` is a trivial fibration. -/
theorem diagramLimit_iff_trivialFibrations (p : K ⟶ X) :
    (∀ v : (sliceOver p) _⦋0⦌,
      trivialFibrations (Published3.SliceOver.forget (const v : Δ[0] ⟶ sliceOver p)) →
        ∃ c : DiagramLimit p, c.1 = (joinCone p).app _ v) ∧
      ∀ c : DiagramLimit p, ∃ (v : (sliceOver p) _⦋0⦌) (e : Edge ((joinCone p).app _ v) c.1),
        Nonempty e.InvStruct ∧
          trivialFibrations (Published3.SliceOver.forget (const v : Δ[0] ⟶ sliceOver p)) := by
  refine ⟨fun v hv => ⟨⟨_, ?_⟩, rfl⟩, fun c => ?_⟩
  · exact ((isLimitOfDiagram_iff_trivialFibrations ((joinCone p).app _ v)).2 v (.id _)
      ⟨.invStructId _⟩).2 hv
  · obtain ⟨⟨v, e, he⟩, h⟩ := isLimitOfDiagram_iff_trivialFibrations c.1
    exact ⟨v, e, he, (h v e he).1 c.2⟩

end SSet
