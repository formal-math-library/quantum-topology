import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex

/-!
# Opposites of accessible functors preserving limits have terminal arrows

An accessible functor `G` preserving small limits between presentable infinity-categories has a
small solution set at every object, as every object is compact for some cardinal, so every
`c / G` has an initial object and `Gᵒᵖ` has terminal arrows.

## Main results

* `InfinityCat.hasTerminalArrows_op_of_isRightMap`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- The opposite of an accessible functor preserving small limits has terminal arrows. -/
theorem hasTerminalArrows_op_of_isRightMap (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    {G : D ⟶ C} (hG : IsRightMap.{w} G) : HasTerminalArrows (opFunctor.map G) := by
  refine hasTerminalArrows_of_isStronglyFinal fun d => ?_
  obtain ⟨c, rfl⟩ : ∃ c, opObjEquiv.symm c = d := ⟨opObjEquiv d, Equiv.symm_apply_apply _ _⟩
  obtain ⟨κ, hκ, -, hc⟩ :=
    exists_cardinal_isCardinalCompact hC.sset (ι := PUnit.{w + 1}) (fun _ => c) Cardinal.aleph0
  have hfill := hasSmallFillers_of_locallySmall hC.2.1
  obtain ⟨S, hS, hSx⟩ :=
    exists_solutionSet_of_isCardinalCompact hfill hD G hG.1 hκ (hc PUnit.unit)
  exact exists_isStronglyFinal_overObjects_op G c
    (exists_isStronglyInitial_of_solutionSet hfill hD hG.2 S hSx)

end InfinityCat
