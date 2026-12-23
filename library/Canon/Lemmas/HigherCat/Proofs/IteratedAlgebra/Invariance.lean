import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence

/-!
# Iterated monoids and levelwise weak equivalences

A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and reflects the
conditions of an iterated monoid in `(∞, k)`-categories.

## Main result

* `HigherCat.isIteratedMonoid_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory
open FurtherTheory.FusionLoops.HigherCat

namespace HigherCat

variable {n k : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}

/-- **A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and reflects
iterated monoids.** -/
theorem isIteratedMonoid_iff_of_levelwise (f : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsIteratedMonoid n X ↔ IsIteratedMonoid n Y := by
  refine and_congr (forall_congr' fun a => isCompleteNFoldSegal_iff_of_levelwise
      (Functor.whiskerLeft (prependIndexFunctor a k).op f) (fun _ => kX _) (fun _ => kY _)
      fun _ => hf _) (and_congr ?_ (forall_congr' fun i => forall_congr' fun x =>
    isSegalSpace_iff_of_levelwise (Functor.whiskerLeft (sliceFunctor (Fin.castAdd k i) x).op f)
      (fun _ => kX _) (fun _ => kY _) fun _ => hf _))
  refine forall_congr' fun i => forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [← CartesianMonoidalCategory.comp_toUnit (f.app (op x))]
  exact ⟨fun h => IsWeakEquivalence.of_comp_left (hf _) h, fun h => (hf _).comp h⟩

end HigherCat
