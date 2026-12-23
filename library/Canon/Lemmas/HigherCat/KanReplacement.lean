import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.HigherCat.DwyerKan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Functorial Kan replacement of diagrams of spaces

The functorial Kan replacement of simplicial sets, applied level by level, replaces every diagram
of uple simplicial spaces by a diagram of Kan complexes that receives it by weak homotopy
equivalences, and completes every diagram of simplicial spaces with no simplicial direction.
-/

universe u

open CategoryTheory Limits Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- Every `d`-uple simplicial space `X` has a replacement by Kan complexes: a `d`-uple
simplicial space `P` all of whose levels are Kan complexes, with a map `X ⟶ P` that is a weak
homotopy equivalence at every level. -/
theorem exists_isWeakEquivalence_app_kanComplex {d : ℕ} (X : NUpleSimplicialSpace.{u} d) :
    ∃ (P : NUpleSimplicialSpace.{u} d) (j : X ⟶ P),
      (∀ K, IsWeakEquivalence (j.app K)) ∧ ∀ K, SSet.KanComplex (P.obj K) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  refine ⟨X ⋙ R, (Functor.rightUnitor X).inv ≫ Functor.whiskerLeft X η, fun K => ?_,
    fun K => hR _⟩
  simpa using hη (X.obj K)

/-- Every diagram `X` of `d`-uple simplicial spaces indexed by a category `J` has a replacement
by Kan complexes that is natural in `J`: a diagram `P` all of whose levels are Kan complexes,
with a natural map `X ⟶ P` that is a weak homotopy equivalence at every level. -/
theorem exists_isWeakEquivalence_app_app_kanComplex {J : Type*} [Category J] {d : ℕ}
    (X : J ⥤ NUpleSimplicialSpace.{u} d) :
    ∃ (P : J ⥤ NUpleSimplicialSpace.{u} d) (j : X ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m K, SSet.KanComplex ((P.obj m).obj K) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  refine ⟨X ⋙ (Functor.whiskeringRight _ _ _).obj R,
    { app := fun m => (Functor.rightUnitor (X.obj m)).inv ≫ Functor.whiskerLeft (X.obj m) η
      naturality := ?_ }, fun m K => ?_, fun m K => hR _⟩
  · intro m m' f
    ext k : 2
    simpa using η.naturality ((X.map f).app k)
  · simpa using hη ((X.obj m).obj K)

/-- With no simplicial direction every diagram of simplicial spaces indexed by a category `J`
has a completion that is natural in `J`: a diagram `Y` with a natural map `X ⟶ Y` each of
whose components is a completion map. -/
theorem exists_isCompletion_app_zero {J : Type*} [Category J]
    (X : J ⥤ NUpleSimplicialSpace.{u} 0) :
    ∃ (Y : J ⥤ NUpleSimplicialSpace.{u} 0) (i : X ⟶ Y), ∀ j, IsCompletion (i.app j) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  refine ⟨X ⋙ (Functor.whiskeringRight _ _ _).obj R,
    { app := fun j => (Functor.rightUnitor (X.obj j)).inv ≫ Functor.whiskerLeft (X.obj j) η
      naturality := ?_ }, fun j => ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro j j' f
    ext k : 2
    simpa using η.naturality ((X.map f).app k)
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · intro k
    exact hR _
  · intro i
    exact i.elim0
  · change IsWeakEquivalence _
    simpa using hη _

end HigherCat
