import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Morphisms that pass an object as the braiding does

In a linear braided category a morphism `X ⊗ A ⟶ A ⊗ Y`, where `X` and `Y` are versions of one object
`Z`, may be the braiding of `Z` with `A` up to a scalar. We say how such scalars compose.

## Main definitions

* `FurtherProofs.EmergentFermions.Passes`: the morphism is the braiding up to a scalar.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- The morphism passes `A` as the braiding of `Z` does, up to the scalar `s`. -/
def Passes (s : ℂ) {X Y Z A : M} (u : X ⟶ Z) (v : Y ⟶ Z) (n : X ⊗ A ⟶ A ⊗ Y) : Prop :=
  n ≫ A ◁ v = s • (u ▷ A ≫ (β_ Z A).hom)

namespace Passes

variable {s s' t : ℂ} {X Y Z W X' Y' Z' A B : M} {u : X ⟶ Z} {v : Y ⟶ Z} {n : X ⊗ A ⟶ A ⊗ Y}

/-- What passes may be replaced. -/
theorem comp (h : Passes s u v n) (w : Z ⟶ W) : Passes s (u ≫ w) (v ≫ w) n := by
  unfold Passes at *
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h, Linear.smul_comp, comp_whiskerRight,
    Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_left]

/-- The morphism is natural in what passes. -/
theorem of_comp {n' : X' ⊗ A ⟶ A ⊗ Y'} (h : Passes s u v n) (p : X' ⟶ X) (q : Y' ⟶ Y)
    (hn : n' ≫ A ◁ q = p ▷ A ≫ n) : Passes s (p ≫ u) (q ≫ v) n' := by
  unfold Passes at *
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hn, h, comp_whiskerRight, Category.assoc,
    Linear.comp_smul]

/-- The morphism is natural in what is passed. -/
theorem conj {n' : X ⊗ B ⟶ B ⊗ Y} (h : Passes s u v n) (e : A ⟶ B) [Epi (X ◁ e)]
    (hn : X ◁ e ≫ n' = n ≫ e ▷ Y) : Passes s u v n' := by
  unfold Passes at *
  rw [← cancel_epi (X ◁ e), reassoc_of% hn, ← whisker_exchange, reassoc_of% h, Linear.comp_smul,
    Linear.smul_comp, whisker_exchange_assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right]

/-- The scalar is unique. -/
theorem unique [IsIso u] (h : Passes s u v n) (h' : Passes s' u v n)
    (hz : ¬ Limits.IsZero (Z ⊗ A)) : s = s' := by
  unfold Passes at *
  have e : (s - s') • 𝟙 (Z ⊗ A) = 0 := by
    rw [sub_smul, sub_eq_zero, ← cancel_mono (β_ Z A).hom, ← cancel_epi (u ▷ A), Linear.smul_comp,
      Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp, ← h, ← h']
  by_contra hs
  rw [smul_eq_zero_iff_right (sub_ne_zero.2 hs)] at e
  exact hz ((Limits.IsZero.iff_id_eq_zero _).2 e)

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- Two objects are passed one after the other. -/
theorem paste {w : W ⟶ Z} {m : Y ⊗ B ⟶ B ⊗ W} (h : Passes s u v n) (h' : Passes s' v w m) :
    Passes (s * s') u w
      ((α_ X A B).inv ≫ n ▷ B ≫ (α_ A Y B).hom ≫ A ◁ m ≫ (α_ A B W).inv) := by
  unfold Passes at *
  have e : (α_ A B W).inv ≫ (A ⊗ B) ◁ w = A ◁ B ◁ w ≫ (α_ A B Z).inv := by simp
  simp only [Category.assoc]
  rw [e, ← MonoidalCategory.whiskerLeft_comp_assoc, h', MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_comp]
  have e' : (α_ A Y B).hom ≫ A ◁ v ▷ B = (A ◁ v) ▷ B ≫ (α_ A Z B).hom := by simp
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rw [reassoc_of% e', ← comp_whiskerRight_assoc, h, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, comp_whiskerRight, Category.assoc,
    BraidedCategory.braiding_tensor_right_hom, whiskerRight_tensor, Iso.hom_inv_id_assoc]
  rw [mul_comm s']

/-- Two objects pass one after the other. -/
theorem vcomp {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'} {m : X' ⊗ A ⟶ A ⊗ Y'} (h : Passes s u v n)
    (h' : Passes s' u' v' m) :
    Passes (s * s') (u ⊗ₘ u') (v ⊗ₘ v')
      ((α_ X X' A).hom ≫ X ◁ m ≫ (α_ X A Y').inv ≫ n ▷ Y' ≫ (α_ A Y Y').hom) := by
  unfold Passes at *
  calc
    _ = 𝟙 _ ⊗≫ X ◁ m ⊗≫ ((n ≫ A ◁ v) ▷ Y' ≫ (A ⊗ Z) ◁ v') ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (m ≫ A ◁ v') ⊗≫ (n ≫ A ◁ v) ▷ Z' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = (s * s') • (𝟙 _ ⊗≫ X ◁ u' ▷ A ⊗≫ (X ◁ (β_ Z' A).hom ≫ u ▷ (A ⊗ Z')) ⊗≫
          (β_ Z A).hom ▷ Z' ⊗≫ 𝟙 _) := by
      rw [h, h', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
      simp only [monoidalComp, Linear.comp_smul, Linear.smul_comp, smul_smul]
      congr 1
      monoidal
    _ = _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom,
        MonoidalCategory.tensorHom_def']
      congr 1
      monoidal

theorem tensorδ_braiding (h : (β_ A Z').inv = t • (β_ Z' A).hom) :
    tensorδ Z A Z' B ≫ ((β_ Z A).hom ⊗ₘ (β_ Z' B).hom) ≫ tensorμ A Z B Z' =
      t • (β_ (Z ⊗ Z') (A ⊗ B)).hom := by
  rw [tensorδ, h, tensorμ, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom,
    MonoidalCategory.tensorHom_def]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp]
  congr 1
  monoidal

/-- Two objects pass side by side. The second one meets what the first one passes. -/
theorem tensor {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'} {m : X' ⊗ B ⟶ B ⊗ Y'} (h : Passes s u v n)
    (h' : Passes s' u' v' m) (ht : (β_ A Z').inv = t • (β_ Z' A).hom) :
    Passes (s * s' * t) (u ⊗ₘ u') (v ⊗ₘ v') (tensorδ X A X' B ≫ (n ⊗ₘ m) ≫ tensorμ A Y B Y') := by
  unfold Passes at *
  have e := tensorμ_natural (𝟙 A) v (𝟙 B) v'
  rw [id_tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom] at e
  have e' : (u ⊗ₘ u') ▷ (A ⊗ B) ≫ tensorδ Z A Z' B = tensorδ X A X' B ≫ (u ▷ A ⊗ₘ u' ▷ B) := by
    have e' := tensorμ_natural u (𝟙 A) u' (𝟙 B)
    rw [id_tensorHom_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_id] at e'
    rw [← Category.comp_id (u ▷ A ⊗ₘ u' ▷ B), ← tensorμ_tensorδ, reassoc_of% e',
      tensorδ_tensorμ_assoc]
  rw [Category.assoc, Category.assoc, ← e, tensorHom_comp_tensorHom_assoc, h, h',
    MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight]
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
  rw [← MonoidalCategory.tensorHom_def, ← tensorHom_comp_tensorHom, Category.assoc,
    ← reassoc_of% e', tensorδ_braiding ht, Linear.comp_smul, smul_smul, mul_comm s']

end Passes

end FurtherProofs.EmergentFermions
