/-
Augmentations transported along equivalences and isomorphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SquareCoherence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction

/-!
# Transporting augmentations

An augmentation pulls back along an equivalence with a square, compatibility cancels equivalences,
and both conditions move along isomorphisms of the endomorphisms.

* `HigherFusion.Reduction.pullAug`, `HigherFusion.Reduction.compat_pullAug`: pulling back.
* `HigherFusion.Reduction.Compat.cancel_right`: cancelling an equivalence on the right.
* `HigherFusion.Reduction.IsAlgebra.pull`: the pulled back augmentation is an algebra one.
* `HigherFusion.Reduction.conjSquare`, `HigherFusion.Reduction.Compat.conj`: moving along
  isomorphisms of the endomorphisms.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {X Z : D} {tX : X ⟶ X} {tZ : Z ⟶ Z}
  (E : Bicategory.Equivalence Z X)

/-- Right whiskering with the 1-morphism of an equivalence is faithful. -/
theorem eq_of_whiskerRight_equivalence {W : D} {p q : W ⟶ Z} {x y : p ⟶ q}
    (h : x ▷ E.hom = y ▷ E.hom) : x = y := by
  have key : ∀ z : p ⟶ q, z = (ρ_ p).inv ≫ p ◁ E.unit.hom ≫ (α_ _ _ _).inv ≫
      (z ▷ E.hom) ▷ E.inv ≫ (α_ _ _ _).hom ≫ q ◁ E.unit.inv ≫ (ρ_ q).hom := by
    intro z
    symm
    calc _ = (ρ_ p).inv ≫ (p ◁ E.unit.hom ≫ z ▷ (E.hom ≫ E.inv)) ≫ q ◁ E.unit.inv ≫
          (ρ_ q).hom := by bicategory
      _ = _ := by
        rw [whisker_exchange, Category.assoc, ← Bicategory.whiskerLeft_comp_assoc,
          Iso.hom_inv_id]
        simp
  rw [key x, key y, h]

variable (σ : E.hom ≫ tX ≅ tZ ≫ E.hom) (εX : tX ⟶ 𝟙 X)

/-- The augmentation pulled back along an equivalence. -/
def pullAug : tZ ⟶ 𝟙 Z :=
  (ρ_ tZ).inv ≫ tZ ◁ E.unit.hom ⊗≫ (σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom) ▷ E.inv ⊗≫
    E.unit.inv

/-- The equivalence is compatible. -/
theorem compat_pullAug : Compat (pullAug E σ εX) εX σ := by
  have h : 𝟙 ((E.hom ≫ E.inv) ≫ E.hom) ⊗≫ E.unit.inv ▷ E.hom ⊗≫ 𝟙 E.hom =
      𝟙 ((E.hom ≫ E.inv) ≫ E.hom) ⊗≫ E.hom ◁ E.counit.hom ⊗≫ 𝟙 E.hom := by
    calc _ = 𝟙 ((E.hom ≫ E.inv) ≫ E.hom) ⊗≫ E.unit.inv ▷ E.hom ≫
          ((λ_ E.hom).hom ≫ (ρ_ E.hom).inv) ⊗≫ 𝟙 E.hom := by bicategory
      _ = 𝟙 ((E.hom ≫ E.inv) ≫ E.hom) ⊗≫ (E.unit.inv ≫ E.unit.hom) ▷ E.hom ⊗≫
          E.hom ◁ E.counit.hom ⊗≫ 𝟙 E.hom := by
          rw [← E.left_triangle_hom]
          bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have key : pullAug E σ εX ▷ E.hom ≫ (λ_ E.hom).hom =
      σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom := by
    unfold pullAug
    generalize σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom = y
    calc _ = 𝟙 _ ⊗≫ tZ ◁ E.unit.hom ▷ E.hom ⊗≫ y ▷ (E.inv ≫ E.hom) ⊗≫
          (𝟙 ((E.hom ≫ E.inv) ≫ E.hom) ⊗≫ E.unit.inv ▷ E.hom ⊗≫ 𝟙 E.hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ tZ ◁ E.unit.hom ▷ E.hom ⊗≫
          (y ▷ (E.inv ≫ E.hom) ≫ E.hom ◁ E.counit.hom) ⊗≫ 𝟙 _ := by rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ tZ ◁ (leftZigzag E.unit.hom E.counit.hom) ⊗≫ y ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = _ := by rw [E.left_triangle_hom]; bicategory
  unfold Compat
  rw [key, Iso.hom_inv_id_assoc]

variable {σ εX} {εZ : tZ ⟶ 𝟙 Z}

/-- An augmentation compatible with an equivalence into an algebra is an algebra one. -/
theorem IsAlgebra.pull {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μZ : tZ ≫ tZ ⟶ tZ}
    {ηZ : 𝟙 Z ⟶ tZ} (hX : IsAlgebra μX ηX εX) (hσ : IsMonadNatural μZ ηZ μX ηX σ)
    (hE : Compat εZ εX σ) : IsAlgebra μZ ηZ εZ := by
  have e : εZ ▷ E.hom = σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom ≫ (λ_ E.hom).inv := by
    rw [← Category.assoc (E.hom ◁ εX), hE]
    simp
  constructor
  · refine eq_of_whiskerRight_equivalence E ?_
    have h : ηZ ▷ E.hom ≫ σ.inv = (λ_ E.hom).hom ≫ (ρ_ E.hom).inv ≫ E.hom ◁ ηX := by
      rw [← cancel_mono σ.hom]
      simp [hσ.one]
    rw [comp_whiskerRight, e, reassoc_of% h, ← Bicategory.whiskerLeft_comp_assoc, hX.one]
    simp
  · refine eq_of_whiskerRight_equivalence E ?_
    have h : μZ ▷ E.hom ≫ σ.inv = (α_ _ _ _).hom ≫ tZ ◁ σ.inv ≫ (α_ _ _ _).inv ≫
        σ.inv ▷ tX ≫ (α_ _ _ _).hom ≫ E.hom ◁ μX := by
      rw [← cancel_mono σ.hom]
      simp [hσ.mul]
    rw [comp_whiskerRight, e, reassoc_of% h, ← Bicategory.whiskerLeft_comp_assoc, hX.mul]
    calc _ = 𝟙 _ ⊗≫ tZ ◁ σ.inv ⊗≫ (σ.inv ▷ tX ≫ (E.hom ≫ tX) ◁ εX) ⊗≫ E.hom ◁ εX ⊗≫
          𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ tZ ◁ σ.inv ⊗≫ (tZ ≫ E.hom) ◁ εX ⊗≫
          (σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom ≫ (λ_ E.hom).inv) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ tZ ◁ (σ.inv ≫ E.hom ◁ εX ≫ (ρ_ E.hom).hom ≫ (λ_ E.hom).inv) ⊗≫
          εZ ▷ E.hom ⊗≫ 𝟙 _ := by rw [e]; bicategory
      _ = _ := by rw [← e]; bicategory

/-- Compatibility cancels an equivalence on the right. -/
theorem Compat.cancel_right {W : D} {tW : W ⟶ W} {εW : tW ⟶ 𝟙 W} {F : W ⟶ Z}
    {τ : F ≫ tZ ≅ tW ≫ F} (h : Compat εW εX (pasteSquare τ σ)) (hE : Compat εZ εX σ) :
    Compat εW εZ τ := by
  unfold Compat at h hE ⊢
  simp only [pasteSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  refine eq_of_whiskerRight_equivalence E ?_
  calc _ = 𝟙 _ ⊗≫ F ◁ (εZ ▷ E.hom ≫ (λ_ E.hom).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ σ.inv ⊗≫ F ◁ (σ.hom ≫ εZ ▷ E.hom ≫ (λ_ E.hom).hom) ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ F ◁ (σ.inv ≫ σ.hom) ⊗≫ F ◁ (εZ ▷ E.hom ≫ (λ_ E.hom).hom) ⊗≫ 𝟙 _ := by
              rw [Iso.inv_hom_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ σ.inv ⊗≫ ((F ≫ E.hom) ◁ εX ≫ (ρ_ (F ≫ E.hom)).hom) ⊗≫ 𝟙 _ := by
        rw [← hE]; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ (σ.inv ≫ σ.hom) ⊗≫ τ.hom ▷ E.hom ⊗≫ εW ▷ F ▷ E.hom ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

section Conj

variable {Y : D} {tY tY' : Y ⟶ Y} {tX' : X ⟶ X} {εY : tY ⟶ 𝟙 Y}

/-- A square moved along isomorphisms of the endomorphisms. -/
def conjSquare {F : X ⟶ Y} (φX : tX ≅ tX') (φY : tY ≅ tY') (σ' : F ≫ tY ≅ tX ≫ F) :
    F ≫ tY' ≅ tX' ≫ F :=
  whiskerLeftIso F φY.symm ≪≫ σ' ≪≫ whiskerRightIso φX F

/-- Compatibility moves along isomorphisms of the endomorphisms. -/
theorem Compat.conj {F : X ⟶ Y} (φX : tX ≅ tX') (φY : tY ≅ tY') {σ' : F ≫ tY ≅ tX ≫ F}
    (h : Compat εX εY σ') :
    Compat (φX.inv ≫ εX) (φY.inv ≫ εY) (conjSquare φX φY σ') := by
  unfold Compat conjSquare at *
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  rw [h, hom_inv_whiskerRight_assoc]

/-- Algebra augmentations move along isomorphisms of monads. -/
theorem IsAlgebra.conj {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μX' : tX' ≫ tX' ⟶ tX'}
    {ηX' : 𝟙 X ⟶ tX'} (h : IsAlgebra μX ηX εX) (φ : tX ≅ tX') (h₁ : ηX ≫ φ.hom = ηX')
    (h₂ : μX ≫ φ.hom = φ.hom ▷ tX ≫ tX' ◁ φ.hom ≫ μX') :
    IsAlgebra μX' ηX' (φ.inv ≫ εX) := by
  constructor
  · rw [← h₁, Category.assoc, Iso.hom_inv_id_assoc, h.one]
  · rw [← cancel_epi (φ.hom ▷ tX ≫ tX' ◁ φ.hom), Category.assoc, ← reassoc_of% h₂,
      Iso.hom_inv_id_assoc, h.mul, Category.assoc, ← Bicategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
    simp

end Conj

end HigherFusion.Reduction
