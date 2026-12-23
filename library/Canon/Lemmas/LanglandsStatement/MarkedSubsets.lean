import Canon.DerivedGeometry.RanFunctor
import Canon.Lemmas.LanglandsStatement.MarkedContractible
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Finite subsets with marked points have the homology of the marked points

Let `X : C ⥤ Type u` be a functor of points, for instance the points of a curve over reduced
algebras, and `ι` a finite set of marks. Let `Z` be a subfunctor of the pairs of a non-empty
finite subset `T` and an `ι`-tuple `y`, for instance “each `y j` lies in the closed union of the
graphs of the points of `T`”, such that `Z` contains the pairs with every `y j` in `T` and is
monotone in `T`. Let `Φ` be a strict theory of sheaves with pullback on functors `C ⥤ Type u`,
such as quasi-coherent sheaves on the de Rham prestacks of functors of points, read in homotopy
categories.

If pullback along `F × Ran X ⟶ F` is fully faithful for every `F`, as the contractibility of the
Ran space says, then so is pullback along `Z ⟶ (the tuples y)`. Descent along closed covers is
not needed, although a point of the closed union need not be a point of `T`.

## Main results

* `DerivedGeometry.full_and_faithful_markedSubsets`: the statement.
-/

universe w v u

open CategoryTheory Opposite FunctorToTypes

namespace DerivedGeometry

variable {C : Type w} [Category.{v} C] (X : C ⥤ Type u) (ι : Type u)

/-- The tuples of points indexed by the set of marks. -/
def marks : C ⥤ Type u where
  obj S := ι → X.obj S
  map f := ↾fun y j => X.map f (y j)
  map_id S := by ext y j; simp
  map_comp f g := by ext y j; simp

/-- The pairs of a finite subset of `Z` with marks and a larger finite subset. -/
def enlargements (Z : Subfunctor (prod (finiteSubsets X) (marks X ι))) :
    Subfunctor (prod Z.toFunctor (finiteSubsets X)) where
  obj _ := {p | p.1.1.1.1 ⊆ p.2.1}
  map _ _ hp := Set.image_mono hp

variable {X ι}

/-- Pullback from the tuples of marks to the finite subsets with marks in them is fully faithful
as soon as pullback along every projection forgetting a finite subset is. -/
theorem full_and_faithful_markedSubsets [Finite ι]
    (Z : Subfunctor (prod (finiteSubsets X) (marks X ι)))
    (hmem : ∀ (S : C) (p : (prod (finiteSubsets X) (marks X ι)).obj S),
      Set.range p.2 ⊆ p.1.1 → p ∈ Z.obj S)
    (hmono : ∀ (S : C) (p p' : (prod (finiteSubsets X) (marks X ι)).obj S),
      p.1.1 ⊆ p'.1.1 → p.2 = p'.2 → p ∈ Z.obj S → p' ∈ Z.obj S)
    (Φ : (C ⥤ Type u)ᵒᵖ ⥤ Cat)
    (hX : ∀ F : C ⥤ Type u, (Φ.map (prod.fst (F := F) (G := finiteSubsets X)).op).toFunctor.Full ∧
      (Φ.map (prod.fst (F := F) (G := finiteSubsets X)).op).toFunctor.Faithful) :
    (Φ.map (Z.ι ≫ prod.snd).op).toFunctor.Full ∧
      (Φ.map (Z.ι ≫ prod.snd).op).toFunctor.Faithful := by
  let Γ := Z.toFunctor
  let M := (enlargements X ι Z).toFunctor
  let src : M ⟶ Γ := (enlargements X ι Z).ι ≫ prod.fst
  let tgt : M ⟶ Γ :=
    { app S := ↾fun p => ⟨(p.1.2, p.1.1.1.2), hmono S p.1.1.1 _ p.2 rfl p.1.1.2⟩ }
  let s₀ : Γ ⟶ M := { app S := ↾fun g => ⟨(g, g.1.1), Set.Subset.refl _⟩ }
  let s₁ : Γ ⟶ M :=
    { app S := ↾fun g => ⟨(g, ⟨g.1.1.1 ∪ Set.range g.1.2, g.1.1.2.1.union (Set.finite_range _),
          g.1.1.2.2.mono Set.subset_union_left⟩), Set.subset_union_left⟩
      naturality S S' f := by
        ext g
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        change X.map f '' g.1.1.1 ∪ Set.range (⇑(X.map f) ∘ g.1.2) =
          X.map f '' (g.1.1.1 ∪ Set.range g.1.2)
        rw [Set.image_union]
        exact congrArg _ (Set.range_comp _ _) }
  let u : prod Γ (finiteSubsets X) ⟶ M :=
    { app S := ↾fun p => ⟨(p.1, ⟨p.1.1.1.1 ∪ p.2.1, p.1.1.1.2.1.union p.2.2.1,
          p.2.2.2.mono Set.subset_union_right⟩), Set.subset_union_left⟩
      naturality S S' f := by
        ext p
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        exact (Set.image_union _ _ _).symm }
  let r : prod (marks X ι) (finiteSubsets X) ⟶ Γ :=
    { app S := ↾fun p => ⟨(⟨p.2.1 ∪ Set.range p.1, p.2.2.1.union (Set.finite_range _),
          p.2.2.2.mono Set.subset_union_left⟩, p.1), hmem _ _ Set.subset_union_right⟩
      naturality S S' f := by
        ext p
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change X.map f '' p.2.1 ∪ Set.range (⇑(X.map f) ∘ p.1) =
          X.map f '' (p.2.1 ∪ Set.range p.1)
        rw [Set.image_union]
        exact congrArg _ (Set.range_comp _ _) }
  refine full_and_faithful_map_of_marked Φ (Z.ι ≫ prod.snd) src tgt s₀ s₁ u
    (enlargements X ι Z).ι (Z.ι ≫ prod.lift prod.snd prod.fst) r ?_ rfl rfl ?_ ?_ ?_
    (hX Γ).1 (hX (marks X ι))
  · ext S p
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Set.union_eq_self_of_subset_left p.2)))
  · rfl
  · rfl
  · rfl

end DerivedGeometry
