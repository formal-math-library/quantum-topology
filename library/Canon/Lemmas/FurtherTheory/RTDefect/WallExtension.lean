/-
The functors of the two sides of a wall extend to the folded product of its regions.
-/
import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.RefinedNotions.RTDefect.FoldedTensor
import Canon.TensorCat.DeligneProduct

/-!
# The two sides of a wall

A surface between the regions `i` and `j` acts on the objects of the product of the regions around
a line through `(X, Y) ↦ X ⊗ Y`, a monoidal functor by the inverse braiding.  By the universal
property of the Deligne product this functor extends to the folded product of the two regions.

## Main results

* `FurtherTheory.RTDefect.exists_extension_sides`: the extension.
-/

open CategoryTheory MonoidalCategory TensorCat TensorProduct
open DefectTQFT.RTDefect RefinedNotions

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (R : RegionProduct k θ)

/-- The functor `(X, Y) ↦ X ⊗ Y` of two regions is linear in each of them. -/
theorem isBilinear_sides (i j : Fin n) : IsBilinear k (R.sides i j) := fun X X' Y Y' =>
  ⟨TensorProduct.lift ((tensorHomₗ k ((R.slot i).obj X) ((R.slot i).obj X')
    ((R.slot j).obj Y) ((R.slot j).obj Y')).compl₁₂ ((R.slot i).mapLinearMap k)
      ((R.slot j).mapLinearMap k)), fun f g => TensorProduct.lift.tmul f g⟩

/-- It extends to a linear monoidal functor on every folded product of the two regions. -/
theorem exists_extension_sides {i j : Fin n} (Q : FoldedProduct k (θ i) (θ j)) :
    ∃ (F : Q.carrier ⥤ R.carrier) (_ : F.Monoidal)
      (e : Q.pairing ⋙ F ≅ (R.slot i).prod (R.slot j) ⋙ foldedTensor R.carrier),
      NatTrans.IsMonoidal e.hom ∧ F.Additive ∧ F.Linear k :=
  have := R.hasFiniteBiproducts
  let ⟨F, hF, h₁, h₂, e, he⟩ := exists_monoidal_extension
    (G := (R.slot i).prod (R.slot j) ⋙ foldedTensor R.carrier) Q.isDeligneProduct
    (isBilinear_sides R i j)
  ⟨F, hF, e, he, h₁, h₂⟩

end FurtherTheory.RTDefect

end
