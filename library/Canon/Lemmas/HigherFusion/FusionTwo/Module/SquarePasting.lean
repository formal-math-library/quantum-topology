import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Laws of pseudonaturality for pasted squares

If two families of squares satisfy the laws of a pseudonatural transformation at an identity,
at a composite or at a 2-cell, then so do the squares pasted side by side.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]

section

variable {a b c a' b' c' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}

/-- Pasted squares commute with 2-cells if both squares do. -/
theorem pasteNat_natural {u u' : a ⟶ a'} {v v' : b ⟶ b'} {w w' : c ⟶ c'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₁' : u' ≫ x' ≅ x ≫ v'} {n₂ : v ≫ y' ≅ y ≫ w}
    {n₂' : v' ≫ y' ≅ y ≫ w'} {p : u ⟶ u'} {q : v ⟶ v'} {r : w ⟶ w'}
    (h₁ : p ▷ x' ≫ n₁'.hom = n₁.hom ≫ x ◁ q) (h₂ : q ▷ y' ≫ n₂'.hom = n₂.hom ≫ y ◁ r) :
    p ▷ (x' ≫ y') ≫ (pasteNat n₁' n₂').hom = (pasteNat n₁ n₂).hom ≫ (x ≫ y) ◁ r := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (p ▷ x' ≫ n₁'.hom) ▷ y' ⊗≫ x ◁ n₂'.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n₁.hom ▷ y' ⊗≫ x ◁ (q ▷ y' ≫ n₂'.hom) ⊗≫ 𝟙 _ := by rw [h₁]; bicategory
    _ = _ := by rw [h₂]; bicategory

end

section

variable {a b c : B} {x : a ⟶ b} {y : b ⟶ c} {u : a ⟶ a} {v : b ⟶ b} {w : c ⟶ c}

/-- Pasted squares respect identities if both squares do. -/
theorem pasteNat_id {n₁ : u ≫ x ≅ x ≫ v} {n₂ : v ≫ y ≅ y ≫ w} {eu : u ⟶ 𝟙 a} {ev : v ⟶ 𝟙 b}
    {ew : w ⟶ 𝟙 c} (h₁ : n₁.hom ≫ x ◁ ev = eu ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv)
    (h₂ : n₂.hom ≫ y ◁ ew = ev ▷ y ≫ (λ_ y).hom ≫ (ρ_ y).inv) :
    (pasteNat n₁ n₂).hom ≫ (x ≫ y) ◁ ew =
      eu ▷ (x ≫ y) ≫ (λ_ (x ≫ y)).hom ≫ (ρ_ (x ≫ y)).inv := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ n₁.hom ▷ y ⊗≫ x ◁ (n₂.hom ≫ y ◁ ew) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (n₁.hom ≫ x ◁ ev) ▷ y ⊗≫ 𝟙 _ := by rw [h₂]; bicategory
    _ = _ := by rw [h₁]; bicategory

end

section

variable {a b c a' b' c' a'' b'' c'' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {x'' : a'' ⟶ b''}
  {y : b ⟶ c} {y' : b' ⟶ c'} {y'' : b'' ⟶ c''} {u : a ⟶ a''} {u₁ : a ⟶ a'} {u₂ : a' ⟶ a''}
  {v : b ⟶ b''} {v₁ : b ⟶ b'} {v₂ : b' ⟶ b''} {w : c ⟶ c''} {w₁ : c ⟶ c'} {w₂ : c' ⟶ c''}

/-- Pasted squares respect composites if both squares do. -/
theorem pasteNat_comp {n : u ≫ x'' ≅ x ≫ v} {n₁ : u₁ ≫ x' ≅ x ≫ v₁} {n₂ : u₂ ≫ x'' ≅ x' ≫ v₂}
    {m : v ≫ y'' ≅ y ≫ w} {m₁ : v₁ ≫ y' ≅ y ≫ w₁} {m₂ : v₂ ≫ y'' ≅ y' ≫ w₂}
    {eu : u ⟶ u₁ ≫ u₂} {ev : v ⟶ v₁ ≫ v₂} {ew : w ⟶ w₁ ≫ w₂}
    (hn : n.hom ≫ x ◁ ev = eu ▷ x'' ≫ (α_ _ _ _).hom ≫ u₁ ◁ n₂.hom ≫ (α_ _ _ _).inv ≫
      n₁.hom ▷ v₂ ≫ (α_ _ _ _).hom)
    (hm : m.hom ≫ y ◁ ew = ev ▷ y'' ≫ (α_ _ _ _).hom ≫ v₁ ◁ m₂.hom ≫ (α_ _ _ _).inv ≫
      m₁.hom ▷ w₂ ≫ (α_ _ _ _).hom) :
    (pasteNat n m).hom ≫ (x ≫ y) ◁ ew = eu ▷ (x'' ≫ y'') ≫ (α_ _ _ _).hom ≫
      u₁ ◁ (pasteNat n₂ m₂).hom ≫ (α_ _ _ _).inv ≫ (pasteNat n₁ m₁).hom ▷ w₂ ≫
        (α_ _ _ _).hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ n.hom ▷ y'' ⊗≫ x ◁ (m.hom ≫ y ◁ ew) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (n.hom ≫ x ◁ ev) ▷ y'' ⊗≫ x ◁ (v₁ ◁ m₂.hom ⊗≫ m₁.hom ▷ w₂) ⊗≫ 𝟙 _ := by
        rw [hm]; bicategory
    _ = 𝟙 _ ⊗≫ eu ▷ (x'' ≫ y'') ⊗≫ u₁ ◁ n₂.hom ▷ y'' ⊗≫
          (n₁.hom ▷ (v₂ ≫ y'') ≫ (x ≫ v₁) ◁ m₂.hom) ⊗≫ x ◁ m₁.hom ▷ w₂ ⊗≫ 𝟙 _ := by
        rw [hn]; bicategory
    _ = _ := by
        rw [← whisker_exchange n₁.hom m₂.hom]; bicategory

end

end HigherFusion
