import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.InertOrNull

/-!
# The condition on mapping spaces in the definition of an ∞-operad is not redundant

The simplicial subset of `N(Fin_*)` of the maps that are inert or null is an ∞-category in which
inert maps have coCartesian lifts and every family of colours is a family of projections, and it
is not an ∞-operad: the map from `⟨1⟩` onto the first point of `⟨2⟩` is missing although both of
its components are there.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- **The subset is not an ∞-operad.** The missing map onto the first point of `⟨2⟩` has both
components in the subset. -/
theorem not_isInfinityOperad_inertOrNull :
    ¬ IsInfinityOperad (NFin.arrows inertOrNull.{u}).ι := fun h => by
  obtain ⟨-, -, hseg⟩ := (NFin.arrows.conditions_iff inertOrNull_id).1 h.2
  have hf := hseg (a := FinPtd.of 1) (n := 2) (fun _ => some 0) fun i => by
    show FinPointed.inertOrZero _
    rw [Functor.map_comp]
    have hi := FinPointed.inertOrZero_single_comp_proj i
    have hp : FinPtd.toFinPointed.map (FinPtd.rho.{u} 2 i) = FinPointed.proj 2 i :=
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl))
    rw [hp]
    exact hi
  exact FinPointed.not_inertOrZero_single hf

end FoundationalLemmas.InfinityOperad
