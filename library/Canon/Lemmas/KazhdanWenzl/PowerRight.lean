/-
Tensor powers bracketed to the left and to the right.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.KazhdanWenzl.PowerHecke

/-!
# The right bracketed tensor powers

The canonical isomorphism of the power `lpow X n`, bracketed to the left, with the power
`BraidRep.tensorPow X n`, bracketed to the right, takes the braiding placed on the factors
`i + 1`, `i + 2` to the `i`-th generator of the braid action.

* `KazhdanWenzl.rightPowIso`: the isomorphism.
* `KazhdanWenzl.ePlace_braiding_comp_rightPowIso`: the correspondence of the braidings.
-/

open CategoryTheory MonoidalCategory BraidRep

namespace KazhdanWenzl

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The canonical isomorphism from the left bracketed to the right bracketed tensor power. -/
def rightPowIso (X : C) : ∀ n, lpow X n ≅ tensorPow X n
  | 0 => Iso.refl _
  | n + 1 => lpowSuccIso X n ≪≫ whiskerLeftIso X (rightPowIso X n)

variable [BraidedCategory C]

/-- The braiding on the first two factors of a left bracketed power, moved to the front, is the
braiding of the first two factors. -/
theorem ePlace_braiding_zero (X : C) : ∀ m : ℕ,
    ePlace (β_ X X).hom (m + 2) 0 ≫ (lpowSuccIso X (m + 1)).hom ≫ X ◁ (lpowSuccIso X m).hom =
      ((lpowSuccIso X (m + 1)).hom ≫ X ◁ (lpowSuccIso X m).hom) ≫ (braidFirst X (lpow X m)).hom
  | 0 => by
    rw [show ePlace (β_ X X).hom (0 + 2) 0 = lastTwo (β_ X X).hom (lpow X 0) from ePlace_last _ 0,
      braidFirst_hom, lpowSuccIso_succ]
    simp only [lastTwo, lpowSuccIso, lpow, iterObj, Iso.trans_hom, whiskerRightIso_hom,
      Iso.symm_hom]
    monoidal
  | m + 1 => by
    have ih := congrArg (fun f => f ▷ X) (ePlace_braiding_zero X m)
    simp only [comp_whiskerRight, Category.assoc] at ih
    have e : (lpowSuccIso X (m + 1 + 1)).hom ≫ X ◁ (lpowSuccIso X (m + 1)).hom =
        (lpowSuccIso X (m + 1)).hom ▷ X ≫ (X ◁ (lpowSuccIso X m).hom) ▷ X ≫
          (α_ X (X ⊗ lpow X m) X).hom ≫ X ◁ (α_ X (lpow X m) X).hom := by
      rw [lpowSuccIso_succ X (m + 1), lpowSuccIso_succ X m]
      simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      monoidal
    rw [show ePlace (β_ X X).hom (m + 1 + 2) 0 = ePlace (β_ X X).hom (m + 2) 0 ▷ X from
      ePlace_succ _ (m := m + 2) (by omega), e, reassoc_of% ih]
    simp only [Category.assoc, braidFirst_hom, lpow_succ]
    monoidal

/-- **The placed braidings are the generators of the braid action.** -/
theorem ePlace_braiding_comp_rightPowIso (X : C) : ∀ (m : ℕ) (i : Fin m),
    ePlace (β_ X X).hom (m + 1) i ≫ (rightPowIso X (m + 1)).hom =
      (rightPowIso X (m + 1)).hom ≫ (gen X m i).hom
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change ePlace (β_ X X).hom (m + 2) 0 ≫ (lpowSuccIso X (m + 1)).hom ≫
          X ◁ ((lpowSuccIso X m).hom ≫ X ◁ (rightPowIso X m).hom) =
        ((lpowSuccIso X (m + 1)).hom ≫
          X ◁ ((lpowSuccIso X m).hom ≫ X ◁ (rightPowIso X m).hom)) ≫
            (braidFirst X (tensorPow X m)).hom
      rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% ePlace_braiding_zero X m,
        Category.assoc, Category.assoc, BraidRep.braidFirst_naturality]
    | succ j =>
      change ePlace (β_ X X).hom (m + 2) ((j : ℕ) + 1) ≫
          (lpowSuccIso X (m + 1)).hom ≫ X ◁ (rightPowIso X (m + 1)).hom =
        ((lpowSuccIso X (m + 1)).hom ≫ X ◁ (rightPowIso X (m + 1)).hom) ≫ X ◁ (gen X m j).hom
      rw [← shiftL_ePlace _ (show (j : ℕ) + 2 ≤ m + 1 by omega), shiftL, lpowSucc'_eq_symm,
        Iso.symm_inv, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ePlace_braiding_comp_rightPowIso X m j,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]

end KazhdanWenzl
