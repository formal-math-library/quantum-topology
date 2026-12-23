/-
The product of two regions is their Deligne product.
-/
import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.RegionPair
import Canon.TensorCat.Deligne

/-!
# The product of two regions

The functor `(X, Y) ↦ X ⊗ Y` exhibits a product of two regions as the Deligne product of their
categories (`FurtherTheory.RTDefect.isDeligneProduct_sides`).
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

universe v u

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {C : Fin 2 → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- A product of two regions is the Deligne product of their categories. -/
theorem isDeligneProduct_sides (E : RegionProduct k θ) : IsDeligneProduct k (E.sides 0 1) where
  hasFiniteBiproducts := E.hasFiniteBiproducts
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := E.exists_homEquiv (Fin.cons X (Fin.cons Y finZeroElim))
      (Fin.cons X' (Fin.cons Y' finZeroElim))
    let j (A : C 0) (B : C 1) : orderedTensor (fun i => (E.slot i).obj
        ((Fin.cons A (Fin.cons B finZeroElim) : ∀ i, C i) i)) ≅
        (E.slot 0).obj A ⊗ (E.slot 1).obj B :=
      whiskerLeftIso _ (ρ_ ((E.slot 1).obj B))
    refine ⟨(piTensorPairEquiv (k := k) (M := fun i => (Fin.cons X (Fin.cons Y finZeroElim) :
        ∀ i, C i) i ⟶ (Fin.cons X' (Fin.cons Y' finZeroElim) : ∀ i, C i) i)).symm.trans
        (e.trans (Linear.homCongr k (j X Y) (j X' Y'))), fun f g => ?_⟩
    change Linear.homCongr k (j X Y) (j X' Y') (e ((piTensorPairEquiv (k := k)).symm _)) = _
    erw [piTensorPairEquiv_symm_tmul, he]
    rw [Linear.homCongr_apply]
    change ((E.slot 0).obj X ◁ (ρ_ ((E.slot 1).obj Y)).inv ≫
        ((E.slot 0).map f ⊗ₘ ((E.slot 1).map g ⊗ₘ 𝟙 (𝟙_ E.carrier)))) ≫
      (E.slot 0).obj X' ◁ (ρ_ ((E.slot 1).obj Y')).hom = (E.slot 0).map f ⊗ₘ (E.slot 1).map g
    rw [tensorHom_id, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      Category.assoc, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp]
    simp
  exists_biproduct Z := by
    obtain ⟨m, X, b, ⟨hb⟩, hZ⟩ := E.exists_biproduct Z
    let j (a : Fin m) : orderedTensor (fun i => (E.slot i).obj (X a i)) ≅
        (E.slot 0).obj (X a 0) ⊗ (E.slot 1).obj (X a 1) :=
      whiskerLeftIso _ (ρ_ ((E.slot 1).obj (X a 1)))
    refine ⟨m, fun a => X a 0, fun a => X a 1,
      { pt := b.pt
        π := fun a => b.π a ≫ (j a).hom
        ι := fun a => (j a).inv ≫ b.ι a
        ι_π := fun a a' => ?_ }, ⟨Limits.isBilimitOfTotal _ ?_⟩, hZ⟩
    · rw [Category.assoc, ← Category.assoc (b.ι a), b.ι_π]
      split_ifs with h
      · subst h; simp
      · simp
    · simpa using Limits.IsBilimit.total hb

end FurtherTheory.RTDefect
