/-
Evaluation of functors at a vertex.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Evaluation of functors at a vertex

Evaluation `Fun(K, X) ⟶ X` at a vertex of `K` is natural in `X`, is compatible with restriction
along maps of simplicial sets, and is an isomorphism when `K` has at most one simplex in each
degree.

## Main results

* `SSet.ihom_map_comp_lift_const_ev`: naturality in the values.
* `SSet.pre_app_comp_lift_const_ev`: compatibility with restriction.
* `SSet.isIso_lift_const_ev`: evaluation at the vertex of a point is an isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {K L : SSet.{u}}

/-- Evaluation at a vertex is natural in the values. -/
theorem ihom_map_comp_lift_const_ev (k : K _⦋0⦌) {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom K).map f ≫ lift (const k) (𝟙 ((ihom K).obj Y)) ≫ (ihom.ev K).app Y =
      lift (const k) (𝟙 ((ihom K).obj X)) ≫ (ihom.ev K).app X ≫ f := by
  rw [← ihom.ev_naturality, comp_lift_assoc, lift_whiskerLeft_assoc, comp_const,
    Category.comp_id, Category.id_comp]

/-- Evaluation at a vertex after restriction is evaluation at its image. -/
theorem pre_app_comp_lift_const_ev (g : L ⟶ K) (l : L _⦋0⦌) (X : SSet.{u}) :
    (pre g).app X ≫ lift (const l) (𝟙 ((ihom L).obj X)) ≫ (ihom.ev L).app X =
      lift (const (g.app _ l)) (𝟙 ((ihom K).obj X)) ≫ (ihom.ev K).app X := by
  rw [comp_lift_assoc, comp_const, Category.comp_id]
  calc lift (const l) ((pre g).app X) ≫ (ihom.ev L).app X
      = lift (const l) (𝟙 _) ≫ (L ◁ (pre g).app X) ≫ (ihom.ev L).app X := by
        rw [lift_whiskerLeft_assoc, Category.id_comp]
    _ = lift (const l) (𝟙 _) ≫ (g ▷ _) ≫ (ihom.ev K).app X := by
        rw [id_tensor_pre_app_comp_ev]
    _ = lift (const (g.app _ l)) (𝟙 _) ≫ (ihom.ev K).app X := by
        rw [lift_whiskerRight_assoc, const_comp]

/-- Evaluation at the vertex of a simplicial set with at most one simplex in each degree is an
isomorphism. -/
theorem isIso_lift_const_ev [hK : ∀ n, Subsingleton (K.obj n)] (k : K _⦋0⦌) (X : SSet.{u}) :
    IsIso (lift (const k) (𝟙 ((ihom K).obj X)) ≫ (ihom.ev K).app X) := by
  have key : ∀ {Z : SSet.{u}} (a b : Z ⟶ K), a = b := fun a b => by
    ext n z
    exact Subsingleton.elim _ _
  refine ⟨curry (snd K X), uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev,
      ← Category.assoc (snd K _), comp_lift, Category.comp_id]
    rw [key (snd K _ ≫ const k) (fst K _), lift_fst_snd, Category.id_comp]
  · calc curry (snd K X) ≫ lift (const k) (𝟙 _) ≫ (ihom.ev K).app X
        = lift (const k) (𝟙 X) ≫ (K ◁ curry (snd K X)) ≫ (ihom.ev K).app X := by
          rw [comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
            Category.id_comp]
      _ = 𝟙 X := by
          rw [whiskerLeft_curry_ihom_ev_app]
          exact lift_snd _ _

end SSet
