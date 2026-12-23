import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines
import Canon.Lemmas.TensorCat.Centralizer

/-!
# Charges of sums, retracts and duals

## Main results

* `FurtherProofs.EmergentFermions.FermionLines.HasCharge.of_sum`,
  `FurtherProofs.EmergentFermions.FermionLines.HasCharge.of_retract`,
  `FurtherProofs.EmergentFermions.FermionLines.HasCharge.of_exactPairing`: sums, retracts and
  right duals of objects of charge `e` have charge `e`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions.FermionLines

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} {e : ZMod 2}

section Additive

variable [MonoidalPreadditive M]

/-- Zero objects have every charge. -/
theorem HasCharge.of_isZero {X : M} (h : IsZero X) : F.HasCharge e X :=
  (isZero_tensor_left h (F.line 1)).eq_of_src _ _

/-- A sum of objects of charge `e` has charge `e`. -/
theorem HasCharge.of_sum {J : Type*} {s : Finset J} {X : M} {f : J → M} (p : ∀ j, X ⟶ f j)
    (i : ∀ j, f j ⟶ X) (h : ∑ j ∈ s, p j ≫ i j = 𝟙 X) (hf : ∀ j ∈ s, F.HasCharge e (f j)) :
    F.HasCharge e X := by
  have key (j) (hj : j ∈ s) : (p j ≫ i j) ▷ F.line 1 ≫ (β_ X _).hom ≫ (β_ _ X).hom =
      sign e • (p j ≫ i j) ▷ F.line 1 := by
    rw [comp_whiskerRight, Category.assoc, TensorCat.doubleBraiding_naturality_left,
      ← Category.assoc (β_ _ _).hom, hf j hj]
    simp
  have hid : (∑ j ∈ s, p j ≫ i j) ▷ F.line 1 = 𝟙 (X ⊗ F.line 1) := by rw [h, id_whiskerRight]
  unfold HasCharge
  rw [← Category.id_comp ((β_ X _).hom ≫ _), ← hid, sum_whiskerRight, Preadditive.sum_comp,
    Finset.sum_congr rfl key, Finset.smul_sum]

/-- A retract of an object of charge `e` has charge `e`. -/
theorem HasCharge.of_retract {X Y : M} (r : Retract X Y) (h : F.HasCharge e Y) :
    F.HasCharge e X :=
  .of_sum (s := {()}) (fun _ => r.i) (fun _ => r.r) (by simp) fun _ _ => h

end Additive

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- A right dual of an object of charge `e` has charge `e`. -/
theorem HasCharge.of_exactPairing {X X' : M} [ExactPairing X X'] (h : F.HasCharge e X) :
    F.HasCharge e X' := by
  have hu : (β_ (𝟙_ M) (F.line 1)).hom ≫ (β_ (F.line 1) (𝟙_ M)).hom = 𝟙 _ :=
    TensorCat.centralize_unit_left _
  have hn := TensorCat.doubleBraiding_naturality_left (η_ X X') (F.line 1)
  rw [reassoc_of% hu, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom] at hn
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at hn
  rw [← comp_whiskerRight_assoc, h] at hn
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id_assoc] at hn
  replace hn := congrArg (sign e • ·) hn
  simp only [smul_smul, sign_mul_self, one_smul] at hn
  refine (tensorLeftHomEquiv _ X X' _).injective ?_
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [← cancel_mono (α_ X X' _).inv]
  simp [hn]

end FurtherProofs.EmergentFermions.FermionLines
