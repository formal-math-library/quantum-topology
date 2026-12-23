/-
Placed endomorphisms on the two bracketings of the tensor powers of an object.
-/
import Canon.Lemmas.BraidRep.TemperleyLieb
import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Placed endomorphisms on the two bracketings of tensor powers

* `KazhdanWenzl.lpowTensorPowIso`: the canonical isomorphism from the left-normed tensor power to
  the right-normed one.
* `KazhdanWenzl.toTensorPow`: conjugation by these isomorphisms.
* `KazhdanWenzl.toTensorPow_ePlace`: an endomorphism of two neighbouring factors, carried to
  the right-normed powers.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The canonical isomorphism from the left-normed power to the right-normed one. -/
def lpowTensorPowIso (X : C) : ∀ n, lpow X n ≅ BraidRep.tensorPow X n
  | 0 => Iso.refl _
  | n + 1 => lpowSuccIso X n ≪≫ whiskerLeftIso X (lpowTensorPowIso X n)

/-- A morphism of left-normed powers as one of right-normed powers. -/
def toTensorPow {n m : ℕ} (f : lpow X n ⟶ lpow X m) :
    BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m :=
  (lpowTensorPowIso X n).inv ≫ f ≫ (lpowTensorPowIso X m).hom

/-- The identity is carried to the identity. -/
@[simp]
theorem toTensorPow_id (n : ℕ) :
    toTensorPow (𝟙 (lpow X n)) = 𝟙 (BraidRep.tensorPow X n) := by
  simp [toTensorPow]

/-- Composites are carried to composites. -/
theorem toTensorPow_comp {n m l : ℕ} (f : lpow X n ⟶ lpow X m) (g : lpow X m ⟶ lpow X l) :
    toTensorPow (f ≫ g) = toTensorPow f ≫ toTensorPow g := by
  simp [toTensorPow]

/-- Every morphism of right-normed powers is carried from one of left-normed powers. -/
theorem toTensorPow_surjective {n m : ℕ}
    (f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m) :
    ∃ g : lpow X n ⟶ lpow X m, toTensorPow g = f :=
  ⟨(lpowTensorPowIso X n).hom ≫ f ≫ (lpowTensorPowIso X m).inv, by simp [toTensorPow]⟩

/-- One more factor on the left, for any bracketings. -/
theorem conj_whiskerLeft {A A' B B' P Q : C} (s : P ≅ X ⊗ A) (t : Q ≅ X ⊗ A') (φ : A ≅ B)
    (ψ : A' ≅ B') (f : A ⟶ A') :
    (s ≪≫ whiskerLeftIso X φ).inv ≫ (s.hom ≫ X ◁ f ≫ t.inv) ≫ (t ≪≫ whiskerLeftIso X ψ).hom =
      X ◁ (φ.inv ≫ f ≫ ψ.hom) := by
  simp

/-- One more factor on the left is tensoring with `X` on the left. -/
theorem toTensorPow_shiftL {n m : ℕ} (f : lpow X n ⟶ lpow X m) :
    toTensorPow (shiftL f) = X ◁ toTensorPow f := by
  rw [shiftL_eq]
  exact conj_whiskerLeft (lpowSuccIso X n) (lpowSuccIso X m) (lpowTensorPowIso X n)
    (lpowTensorPowIso X m) f

/-- The splitting off of two factors, tensored with `X` on the right. -/
theorem conj_onFirstTwo_whiskerRight {L₀ L₁ L₂ : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀)
    (e : X ⊗ X ⟶ X ⊗ X) :
    ((s.hom ≫ X ◁ t.hom) ≫ BraidRep.onFirstTwo X L₀ e ≫ X ◁ t.inv ≫ s.inv) ▷ X =
      ((whiskerRightIso s X ≪≫ α_ X L₁ X).hom ≫ X ◁ (whiskerRightIso t X ≪≫ α_ X L₀ X).hom) ≫
        BraidRep.onFirstTwo X (L₀ ⊗ X) e ≫
        X ◁ (whiskerRightIso t X ≪≫ α_ X L₀ X).inv ≫ (whiskerRightIso s X ≪≫ α_ X L₁ X).inv := by
  simp only [BraidRep.onFirstTwo, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
  monoidal

/-- The splitting off of two factors, followed by an isomorphism of the rest. -/
theorem conj_onFirstTwo {L₀ L₁ L₂ B : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀) (φ : L₀ ≅ B)
    (e : X ⊗ X ⟶ X ⊗ X) :
    (s ≪≫ whiskerLeftIso X (t ≪≫ whiskerLeftIso X φ)).inv ≫
        ((s.hom ≫ X ◁ t.hom) ≫ BraidRep.onFirstTwo X L₀ e ≫ X ◁ t.inv ≫ s.inv) ≫
          (s ≪≫ whiskerLeftIso X (t ≪≫ whiskerLeftIso X φ)).hom =
      BraidRep.onFirstTwo X B e := by
  simp only [BraidRep.onFirstTwo, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

/-- On two factors the last and the first place agree. -/
theorem lastTwo_tensorUnit_eq (e : X ⊗ X ⟶ X ⊗ X) :
    lastTwo e (𝟙_ C) =
      ((whiskerRightIso (λ_ X ≪≫ (ρ_ X).symm) X ≪≫ α_ X (𝟙_ C) X).hom ≫
          X ◁ (λ_ X ≪≫ (ρ_ X).symm).hom) ≫
        BraidRep.onFirstTwo X (𝟙_ C) e ≫
        X ◁ (λ_ X ≪≫ (ρ_ X).symm).inv ≫
          (whiskerRightIso (λ_ X ≪≫ (ρ_ X).symm) X ≪≫ α_ X (𝟙_ C) X).inv := by
  simp only [BraidRep.onFirstTwo, lastTwo, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

section Place

variable [Preadditive C]

/-- The first place, through the isomorphism that splits two factors off on the left. -/
theorem ePlace_zero_eq_conj (e : X ⊗ X ⟶ X ⊗ X) : ∀ n,
    ePlace e (n + 2) 0 =
      ((lpowSuccIso X (n + 1)).hom ≫ X ◁ (lpowSuccIso X n).hom) ≫
        BraidRep.onFirstTwo X (lpow X n) e ≫
        X ◁ (lpowSuccIso X n).inv ≫ (lpowSuccIso X (n + 1)).inv
  | 0 => by
    rw [ePlace_last]
    exact lastTwo_tensorUnit_eq e
  | n + 1 => by
    rw [ePlace_succ e (show 0 + 2 ≤ n + 2 by omega), ePlace_zero_eq_conj e n]
    exact conj_onFirstTwo_whiskerRight (lpowSuccIso X (n + 1)) (lpowSuccIso X n) e

/-- An endomorphism of two neighbouring factors keeps its place. -/
theorem toTensorPow_ePlace (e : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    toTensorPow (ePlace e (n + 1) i) = BraidRep.place X e n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [BraidRep.place_zero, Fin.val_zero, ePlace_zero_eq_conj]
      exact conj_onFirstTwo (lpowSuccIso X (n + 1)) (lpowSuccIso X n) (lpowTensorPowIso X n) e
    | succ j =>
      rw [Fin.val_succ, BraidRep.place_succ, ← toTensorPow_ePlace e n j,
        ← shiftL_ePlace e (show (j : ℕ) + 2 ≤ n + 1 by omega), toTensorPow_shiftL]

end Place

end KazhdanWenzl
