/-
The product of one region is its category.
-/
import Canon.DefectTQFT.RTDefect.RegionProduct
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# A single region

The functor of the only factor of a product of one region is fully faithful, and essentially
surjective when the category of the region has finite direct sums: an object of this product is an
object of that category.

* `FurtherTheory.RTDefect.bijective_slot_map`, `FurtherTheory.RTDefect.exists_slot_iso`.
-/

open CategoryTheory MonoidalCategory Limits TensorCat DefectTQFT.RTDefect PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {C : Fin 1 → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (R : RegionProduct k θ)

/-- The functor of the only factor is fully faithful. -/
theorem bijective_slot_map (X Y : C 0) :
    Function.Bijective ((R.slot 0).map : (X ⟶ Y) → _) := by
  let X' : ∀ i, C i := fun i => (Fin.eq_zero i).symm ▸ X
  let Y' : ∀ i, C i := fun i => (Fin.eq_zero i).symm ▸ Y
  obtain ⟨e, he⟩ := R.exists_homEquiv X' Y'
  let e' : (X ⟶ Y) ≃ₗ[k] (orderedTensor (fun i => (R.slot i).obj (X' i)) ⟶
      orderedTensor fun i => (R.slot i).obj (Y' i)) :=
    (subsingletonEquiv (R := k) (s := fun i => X' i ⟶ Y' i) 0).symm.trans e
  have key : ∀ f : X ⟶ Y, e' f = (R.slot 0).map f ⊗ₘ 𝟙 (𝟙_ R.carrier) := fun f => by
    change e ((subsingletonEquiv (R := k) (s := fun i => X' i ⟶ Y' i) 0).symm f) = _
    rw [subsingletonEquiv_symm_apply, he]
    change (R.slot 0).map _ ⊗ₘ 𝟙 _ = _
    simp only [Function.update, dite_true]
    rfl
  have inj : ∀ f g : (R.slot 0).obj X ⟶ (R.slot 0).obj Y,
      f ⊗ₘ 𝟙 (𝟙_ R.carrier) = g ⊗ₘ 𝟙 (𝟙_ R.carrier) → f = g := fun f g h => by
    rw [tensorHom_id, tensorHom_id] at h
    exact (cancel_epi (ρ_ _).hom).1 ((rightUnitor_naturality f).symm.trans
      ((congrArg (· ≫ (ρ_ _).hom) h).trans (rightUnitor_naturality g)))
  refine ⟨fun f g h => e'.injective ?_, fun g => ?_⟩
  · rw [key, key, h]
  · obtain ⟨f, hf⟩ := e'.surjective (g ⊗ₘ 𝟙 (𝟙_ R.carrier))
    exact ⟨f, inj _ _ ((key f).symm.trans hf)⟩

/-- An object of the product of one region with direct sums comes from its category. -/
theorem exists_slot_iso [HasFiniteBiproducts (C 0)] (Z : R.carrier) :
    ∃ X : C 0, Nonempty ((R.slot 0).obj X ≅ Z) := by
  obtain ⟨m, X, b, ⟨hb⟩, ⟨hZ⟩⟩ := R.exists_biproduct Z
  have := R.hasFiniteBiproducts
  let e : ∀ a, (R.slot 0).obj (X a 0) ≅ orderedTensor fun i => (R.slot i).obj (X a i) :=
    fun a => (ρ_ ((R.slot 0).obj (X a 0))).symm
  exact ⟨⨁ fun a => X a 0, ⟨Functor.mapBiproduct (R.slot 0) _ ≪≫ biproduct.mapIso e ≪≫
    (biproduct.uniqueUpToIso _ hb).symm ≪≫ hZ⟩⟩

end FurtherTheory.RTDefect

end
