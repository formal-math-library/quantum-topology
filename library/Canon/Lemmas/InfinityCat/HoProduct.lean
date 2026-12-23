import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# The homotopy category of a product

Pairs of classes of maps give a class of maps of the product, naturally in both factors.

## Main definitions and results

* `InfinityCat.hoPair`: the functor from the product of the homotopy categories;
* `InfinityCat.prod_comp_hoPair`: its naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {A A' B B' : SSet.{u}}

/-- The functor from pairs to the homotopy category of the product. -/
def hoPair (A B : SSet.{u}) :
    ((SSet.truncation 2).obj A).HomotopyCategory × ((SSet.truncation 2).obj B).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (A ⊗ B)).HomotopyCategory :=
  HomotopyCategory.BinaryProduct.inverse _ _

/-- The functor from pairs is natural in both factors. -/
theorem prod_comp_hoPair (g : A ⟶ A') (h : B ⟶ B') :
    (mapHomotopyCategory ((SSet.truncation 2).map g)).prod (mapHomotopyCategory ((SSet.truncation 2).map h)) ⋙ hoPair A' B' =
      hoPair A B ⋙ mapHomotopyCategory ((SSet.truncation 2).map (g ⊗ₘ h)) := by
  have e : (mapHomotopyCategory ((SSet.truncation 2).map (fst A B))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A B))) ⋙
      (mapHomotopyCategory ((SSet.truncation 2).map g)).prod (mapHomotopyCategory ((SSet.truncation 2).map h)) =
        mapHomotopyCategory ((SSet.truncation 2).map (g ⊗ₘ h)) ⋙ (mapHomotopyCategory ((SSet.truncation 2).map (fst A' B'))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A' B'))) := by
    refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y f => ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₁ : hoPair A B ⋙ (mapHomotopyCategory ((SSet.truncation 2).map (fst A B))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A B))) = 𝟭 _ :=
    HomotopyCategory.BinaryProduct.inverse_comp_functor ((SSet.truncation 2).obj A)
      ((SSet.truncation 2).obj B)
  have h₂ : (mapHomotopyCategory ((SSet.truncation 2).map (fst A' B'))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A' B'))) ⋙ hoPair A' B' = 𝟭 _ :=
    HomotopyCategory.BinaryProduct.functor_comp_inverse ((SSet.truncation 2).obj A')
      ((SSet.truncation 2).obj B')
  calc (mapHomotopyCategory ((SSet.truncation 2).map g)).prod (mapHomotopyCategory ((SSet.truncation 2).map h)) ⋙ hoPair A' B'
      = (hoPair A B ⋙ (mapHomotopyCategory ((SSet.truncation 2).map (fst A B))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A B)))) ⋙
          (mapHomotopyCategory ((SSet.truncation 2).map g)).prod (mapHomotopyCategory ((SSet.truncation 2).map h)) ⋙ hoPair A' B' := by rw [h₁, Functor.id_comp]
    _ = hoPair A B ⋙ ((mapHomotopyCategory ((SSet.truncation 2).map (fst A B))).prod' (mapHomotopyCategory ((SSet.truncation 2).map (snd A B))) ⋙
          (mapHomotopyCategory ((SSet.truncation 2).map g)).prod (mapHomotopyCategory ((SSet.truncation 2).map h))) ⋙ hoPair A' B' := by
        simp only [Functor.assoc]
    _ = hoPair A B ⋙ mapHomotopyCategory ((SSet.truncation 2).map (g ⊗ₘ h)) := by
        rw [e, Functor.assoc, h₂, Functor.comp_id]

end InfinityCat

end
