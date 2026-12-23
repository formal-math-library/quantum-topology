/-
The tensor product of local modules over a separable algebra is a split coequalizer.
-/
import Canon.Lemmas.Bimod.FreeRetract
import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

/-!
# Tensor products over a separable algebra split

The tensor product over `A` of two local modules `M` and `N` is the coequalizer of the two actions
of `A` on `M ⊗ N`. If `A` is separable and idempotents split, the pair of actions has a split
coequalizer, so every functor preserves the tensor product over `A`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat

namespace Published.LocalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- For a separable algebra `A` the two actions of `A` on the tensor product of two local modules
have a split coequalizer. -/
theorem hasSplitCoequalizer_tensor [IsIdempotentComplete C] (hA : IsSeparableAlgebra A)
    (M N : LocalMod A) : HasSplitCoequalizer (M.act ▷ N.X)
      ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) := by
  obtain ⟨i, hi, hl, -⟩ := TensorCat.Bimod.exists_section_actLeft (A := ⟨A⟩) (B := ⟨A⟩) hA N.toBimod
  let f := M.act ▷ N.X
  let g := (α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft
  let t := M.X ◁ i ≫ (α_ M.X A N.X).inv
  have ht : t ≫ g = 𝟙 _ := by
    simp only [t, g, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, hi, MonoidalCategory.whiskerLeft_id]
  have hM : M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ MonObj.mul ≫ M.act := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  have hq : f ≫ t ≫ f = g ≫ t ≫ f := by
    simp only [t, f, g, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hl, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hM]
    monoidal
  obtain ⟨Z, j, p, hj, hp⟩ := IsIdempotentComplete.idempotents_split _ (t ≫ f)
    (by rw [Category.assoc, hq, ← Category.assoc t g, ht, Category.id_comp])
  have h {W : C} (x : W ⟶ M.X ⊗ N.X) : x ≫ p = x ≫ t ≫ f ≫ p := by
    rw [← reassoc_of% hp, hj, Category.comp_id]
  exact ⟨Z, p, ⟨IsSplitCoequalizer.mk j t ((h f).trans (((reassoc_of% hq) p).trans (h g).symm)) hj ht
    hp.symm⟩⟩

end Published.LocalModule
