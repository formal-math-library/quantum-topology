/-
Twists that correspond on some objects correspond on tensor products and summands.
-/
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.FactorizableUnimodular

/-!
# Comparing twists along a braided functor

Let `F` be a braided functor and `θ`, `θ'` twists of its source and its target.  The objects `X`
with `F (θ_X) = θ'_{F X}` are closed under tensor products and contain the unit; when `F` is
additive they are closed under direct summands of finite direct sums.

* `FurtherTheorems.VerlindeTilting.map_twist_tensor`, `FurtherTheorems.VerlindeTilting.map_twist_unit`,
  `FurtherTheorems.VerlindeTilting.map_twist_of_sum_eq_id`.
-/

namespace FurtherTheorems.VerlindeTilting

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Two twists that correspond on `X` and `Y` correspond on `X ⊗ Y`. -/
theorem map_twist_tensor (hθ : TensorCat.IsTwist θ) (hθ' : TensorCat.IsTwist θ') {X Y : C}
    (hX : F.map (θ.hom.app X) = θ'.hom.app (F.obj X))
    (hY : F.map (θ.hom.app Y) = θ'.hom.app (F.obj Y)) :
    F.map (θ.hom.app (X ⊗ Y)) = θ'.hom.app (F.obj (X ⊗ Y)) := by
  have hn := θ'.hom.naturality (μ F X Y)
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  have h1 : μ F X Y ≫ F.map (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (F.map (θ.hom.app X) ⊗ₘ F.map (θ.hom.app Y)) ≫ μ F X Y := (μ_natural F _ _).symm
  rw [← cancel_epi (μ F X Y), hn, hθ' (F.obj X) (F.obj Y), hθ X Y, ← Category.assoc (β_ X Y).hom,
    F.map_comp, TensorCat.map_braiding_comp_braiding, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc, h1, hX, hY]

/-- Two twists correspond on the unit. -/
theorem map_twist_unit (hθ : TensorCat.IsTwist θ) (hθ' : TensorCat.IsTwist θ') :
    F.map (θ.hom.app (𝟙_ C)) = θ'.hom.app (F.obj (𝟙_ C)) := by
  have hn := θ'.hom.naturality (ε F)
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [← cancel_epi (ε F), hn, hθ.app_tensorUnit, hθ'.app_tensorUnit]
  exact ((congrArg _ (F.map_id _)).trans (Category.comp_id _)).trans (Category.id_comp _).symm

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- Two automorphisms of the identity functors that correspond on the members of a family correspond
on every direct summand of its direct sum. -/
theorem map_twist_of_sum_eq_id [Preadditive C] [Preadditive D] [F.Additive] {J : Type*}
    [Fintype J] {X : C} {Z : J → C} (i : ∀ j, X ⟶ Z j) (p : ∀ j, Z j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X)
    (hZ : ∀ j, F.map (θ.hom.app (Z j)) = θ'.hom.app (F.obj (Z j))) :
    F.map (θ.hom.app X) = θ'.hom.app (F.obj X) := by
  have h1 : ∀ j, F.map (i j) ≫ F.map (p j) ≫ F.map (θ.hom.app X) =
      F.map (i j) ≫ F.map (p j) ≫ θ'.hom.app (F.obj X) := fun j => by
    have h2 := θ.hom.naturality (p j)
    have h3 := θ'.hom.naturality (F.map (p j))
    dsimp only [Functor.id_obj, Functor.id_map] at h2 h3
    rw [← F.map_comp, h2, F.map_comp, hZ j, h3]
  have h4 : ∑ j, F.map (i j) ≫ F.map (p j) = 𝟙 (F.obj X) := by
    simp only [← F.map_comp]
    rw [← F.map_sum, h, F.map_id]
  have h5 : ∀ f : F.obj X ⟶ F.obj X, ∑ j, F.map (i j) ≫ F.map (p j) ≫ f = f := fun f => by
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, h4, Category.id_comp]
  exact (h5 _).symm.trans ((Finset.sum_congr rfl fun j _ => h1 j).trans (h5 _))

end FurtherTheorems.VerlindeTilting
