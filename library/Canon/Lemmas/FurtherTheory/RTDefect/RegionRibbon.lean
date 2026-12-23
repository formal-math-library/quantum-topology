/-
The product of ribbon regions is a ribbon category.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionDuals
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.RibbonGenerators

/-!
# Products of ribbon regions

The twist of a product of regions commutes with duality on the images of ribbon regions, hence on
their tensor products and on direct sums of these, so everywhere.

## Main results

* `FurtherTheory.RTDefect.isRibbon_regionProduct`: the product of ribbon regions is ribbon.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT.RTDefect

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- On the image of a ribbon region the twist of a product commutes with duality. -/
theorem rightAdjointMate_slot (E : RegionProduct k θ) {i : Fin n} (h : IsRibbon (θ i))
    (X : C i) :
    rightAdjointMate (E.twist.hom.app ((E.slot i).obj X)) =
      E.twist.hom.app (((E.slot i).obj X)ᘁ : E.carrier) := by
  let _ : ExactPairing ((E.slot i).obj X) ((E.slot i).obj (Xᘁ : C i)) :=
    Functor.Monoidal.mapExactPairing (E.slot i) X (Xᘁ : C i)
  apply rightAdjointMate_app_of_exactPairing E.twist ((E.slot i).obj X)
    ((E.slot i).obj (Xᘁ : C i))
  rw [E.twist_slot, E.twist_slot]
  change (E.slot i).map _ ▷ _ ≫ μ (E.slot i) _ _ ≫ (E.slot i).map _ ≫
      Functor.OplaxMonoidal.η (E.slot i) =
    _ ◁ (E.slot i).map _ ≫ μ (E.slot i) _ _ ≫ (E.slot i).map _ ≫
      Functor.OplaxMonoidal.η (E.slot i)
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, h.whiskerRight_app_comp_evaluation]
  rfl

/-- On an ordered tensor product of objects on which a twist commutes with duality, it does so. -/
theorem rightAdjointMate_orderedTensor {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E] {τ : 𝟭 E ≅ 𝟭 E} (hτ : IsTwist τ) :
    ∀ {m : ℕ} (Z : Fin m → E), (∀ a, rightAdjointMate (τ.hom.app (Z a)) = τ.hom.app ((Z a)ᘁ : E)) →
      rightAdjointMate (τ.hom.app (orderedTensor Z)) = τ.hom.app ((orderedTensor Z)ᘁ : E)
  | 0, _, _ =>
    let _ : HasRightDual (𝟙_ E) := RightRigidCategory.rightDual (𝟙_ E)
    rightMate_twist_of_rightMate_twist (𝟙_ E) (𝟙_ E) ((𝟙_ E)ᘁ : E)
      (hτ.rightMate_app_unit (𝟙_ E))
  | _ + 1, Z, h => hτ.rightMate_app_tensor_rightDual (h 0)
      (rightAdjointMate_orderedTensor hτ (fun a => Z a.succ) fun a => h a.succ)

/-- The product of ribbon regions is a ribbon category. -/
theorem isRibbon_regionProduct (E : RegionProduct k θ) (h : ∀ i, IsRibbon (θ i)) :
    IsRibbon E.twist := by
  refine ⟨E.isTwist, fun Z => ?_⟩
  obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := E.exists_biproduct Z
  refine rightAdjointMate_app_of_sum_comp_eq_id E.twist
    (fun a => orderedTensor fun i => (E.slot i).obj (X a i))
    (fun a => e.inv ≫ b.π a) (fun a => b.ι a ≫ e.hom) ?_
    fun a => rightAdjointMate_orderedTensor E.isTwist _ fun i =>
      rightAdjointMate_slot E (h i) (X a i)
  have hsum : e.inv ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.hom = 𝟙 Z := by
    rw [Limits.IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using hsum

end FurtherTheory.RTDefect

end
