import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Mapping spaces of the point and constant morphisms

Maps into the nerve of the category with one morphism are unique, hence so are maps into its
mapping space, and the mapping space from an object to itself receives a map from every
simplicial set, the constant one at the identity.

## Main results

* `InfinityCat.PointMapSpace.hom_ext`: maps into the nerve of the point are equal.
* `InfinityCat.PointMapSpace.mapSpace_hom_ext`: maps into its mapping space are equal.
* `InfinityCat.PointMapSpace.nonempty_hom_mapSpace_self`: constant maps into `Map(x, x)` exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

namespace PointMapSpace

/-- Maps into the nerve of the category with one morphism are equal. -/
theorem hom_ext {X : SSet.{0}} (f g : X ⟶ nerve (Discrete PUnit.{1})) : f = g := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The vertices of the nerve of the category with one morphism are equal. -/
theorem vertex_ext (a b : (nerve (Discrete PUnit.{1})) _⦋0⦌) : a = b :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The edges of the nerve of the category with one morphism are equal. -/
theorem edge_ext (a b : (nerve (Discrete PUnit.{1})) _⦋1⦌) : a = b :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- Maps into a mapping space of the nerve of the category with one morphism are equal. -/
theorem mapSpace_hom_ext {X : SSet.{0}} {a b : (nerve (Discrete PUnit.{1})) _⦋0⦌}
    (f g : X ⟶ SSet.mapSpace (nerve (Discrete PUnit.{1})) a b) : f = g :=
  pullback.hom_ext (MonoidalClosed.uncurry_injective (hom_ext _ _))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every simplicial set maps to the mapping space from a vertex to itself. -/
theorem nonempty_hom_mapSpace_self (M : SSet.{u}) {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty (M ⟶ SSet.mapSpace C x x) := by
  have key : ∀ i : Fin 2, MonoidalClosed.curry (SSet.const x : Δ[1] ⊗ M ⟶ C) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C =
      SSet.const x := fun i => by
    rw [comp_lift_assoc, comp_const, Category.comp_id,
      show lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
          (MonoidalClosed.curry (SSet.const x : Δ[1] ⊗ M ⟶ C)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 M) ≫
          (Δ[1] ◁ MonoidalClosed.curry (SSet.const x : Δ[1] ⊗ M ⟶ C)) from by
        rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, comp_const]
  exact ⟨pullback.lift (MonoidalClosed.curry (SSet.const x))
    (stdSimplex.isTerminalObj₀.from M) (by
      rw [comp_lift, comp_lift]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      all_goals simp only [lift_fst, lift_snd, comp_const]
      · exact key 0
      · exact key 1)⟩

/-- Every simplicial set maps to a mapping space of the nerve of the category with one morphism. -/
theorem nonempty_hom_mapSpace (M : SSet.{0}) (a b : (nerve (Discrete PUnit.{1})) _⦋0⦌) :
    Nonempty (M ⟶ SSet.mapSpace (nerve (Discrete PUnit.{1})) a b) := by
  obtain rfl := vertex_ext a b
  exact nonempty_hom_mapSpace_self M a

end PointMapSpace

end InfinityCat
