import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence

/-!
# Levelwise weak equivalences of diagrams of simplicial sets

With the weak homotopy equivalences as weak equivalences of simplicial sets, the levelwise weak
equivalences of diagrams are those of the projective structure.

## Main results

* `Published3.Links.LevelwiseEquivalence.isLevelwiseWeakEquivalence_iff`
-/

universe u

open CategoryTheory HomotopicalAlgebra

namespace Published3.Links.LevelwiseEquivalence

/-- The weak homotopy equivalences as the weak equivalences of simplicial sets. -/
abbrev sSetWeakEquivalences : CategoryWithWeakEquivalences SSet.{u} :=
  ⟨fun _ _ f => HigherCat.IsWeakEquivalence f⟩

attribute [local instance] sSetWeakEquivalences

/-- The levelwise weak equivalences are the weak equivalences of diagrams. -/
theorem isLevelwiseWeakEquivalence_iff {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{u}}
    (f : X ⟶ Y) : Canon.IsLevelwiseWeakEquivalence f ↔ diagramWeakEquivalences J f :=
  forall_congr' fun j => HigherCat.Bridge.isWeakEquivalence_iff (f.app j)

end Published3.Links.LevelwiseEquivalence
