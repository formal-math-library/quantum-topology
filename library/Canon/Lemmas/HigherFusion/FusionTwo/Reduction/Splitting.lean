/-
The augmentation of a splitting of a commutative monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SquareCoherence

/-!
# Free augmentations

Let a monad `tX` on `X` be split by `F : X ⟶ Z` and `G : Z ⟶ X`, the counit having a section, and
let `Z` carry a monad `tZ` commuting with `G` along a square. When the multiplication of `tX` is
commutative for the square carried by `tX`, the object `Z` has an algebra augmentation of `tZ`
that on `G` is the action of `tX`.

## Main definitions and results

* `HigherFusion.Reduction.Splitting`: the data of a splitting with a section of the counit.
* `HigherFusion.Reduction.Splitting.act`: the action of the monad on `G`.
* `HigherFusion.Reduction.Splitting.aug`: the augmentation.
* `HigherFusion.Reduction.Splitting.aug_whiskerRight`, `HigherFusion.Reduction.Splitting.isAlgebra`:
  its defining equation and the algebra laws.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

/-- A splitting of a monad through `Z`, with a section of the counit. -/
structure Splitting {X : D} {tX : X ⟶ X} (μX : tX ≫ tX ⟶ tX) (ηX : 𝟙 X ⟶ tX) (Z : D) where
  /-- The free 1-morphism. -/
  F : X ⟶ Z
  /-- The forgetful 1-morphism. -/
  G : Z ⟶ X
  /-- The unit. -/
  u : 𝟙 X ⟶ F ≫ G
  /-- The counit. -/
  r : G ≫ F ⟶ 𝟙 Z
  /-- The section of the counit. -/
  s : 𝟙 Z ⟶ G ≫ F
  /-- The identification with the monad. -/
  e : F ≫ G ≅ tX
  s_r : s ≫ r = 𝟙 _
  u_e : u ≫ e.hom = ηX
  mul_e : (𝟙 ((F ≫ G) ≫ F ≫ G) ⊗≫ F ◁ r ▷ G ⊗≫ 𝟙 (F ≫ G)) ≫ e.hom =
    (e.hom ▷ (F ≫ G) ≫ tX ◁ e.hom) ≫ μX
  zigzag : G ◁ u ⊗≫ r ▷ G = (ρ_ G).hom ≫ (λ_ G).inv

namespace Splitting

variable {X Z : D} {tX : X ⟶ X} {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} (S : Splitting μX ηX Z)

/-- The action of the monad on the forgetful 1-morphism. -/
def act : S.G ≫ tX ⟶ S.G :=
  S.G ◁ S.e.inv ⊗≫ S.r ▷ S.G ≫ (λ_ S.G).hom

/-- The action is unital. -/
theorem act_one : S.G ◁ ηX ≫ S.act = (ρ_ S.G).hom := by
  have h : ηX ≫ S.e.inv = S.u := by rw [Iso.comp_inv_eq, S.u_e]
  calc _ = S.G ◁ (ηX ≫ S.e.inv) ⊗≫ S.r ▷ S.G ≫ (λ_ S.G).hom := by unfold act; bicategory
    _ = (S.G ◁ S.u ⊗≫ S.r ▷ S.G) ≫ (λ_ S.G).hom := by rw [h]; bicategory
    _ = _ := by rw [S.zigzag]; simp

/-- The action is associative. -/
theorem act_mul : S.act ▷ tX ≫ S.act = (α_ _ _ _).hom ≫ S.G ◁ μX ≫ S.act := by
  have h : μX ≫ S.e.inv = (S.e.inv ▷ tX ≫ (S.F ≫ S.G) ◁ S.e.inv) ≫
      (𝟙 ((S.F ≫ S.G) ≫ S.F ≫ S.G) ⊗≫ S.F ◁ S.r ▷ S.G ⊗≫ 𝟙 (S.F ≫ S.G)) := by
    rw [← cancel_mono S.e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, S.mul_e]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ S.G ◁ S.e.inv ▷ tX ⊗≫ (S.r ▷ (S.G ≫ tX) ≫ 𝟙 Z ◁ (S.G ◁ S.e.inv)) ⊗≫
        S.r ▷ S.G ⊗≫ 𝟙 _ := by unfold act; bicategory
    _ = 𝟙 _ ⊗≫ S.G ◁ (S.e.inv ▷ tX ≫ (S.F ≫ S.G) ◁ S.e.inv) ⊗≫
        (S.r ▷ (S.G ≫ S.F ≫ S.G) ≫ 𝟙 Z ◁ (𝟙 _ ⊗≫ S.r ▷ S.G ⊗≫ 𝟙 S.G)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ S.G ◁ (S.e.inv ▷ tX ≫ (S.F ≫ S.G) ◁ S.e.inv) ⊗≫
        ((S.G ≫ S.F) ◁ (𝟙 _ ⊗≫ S.r ▷ S.G ⊗≫ 𝟙 S.G) ≫ S.r ▷ S.G) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η := S.r)]
    _ = 𝟙 _ ⊗≫ S.G ◁ ((S.e.inv ▷ tX ≫ (S.F ≫ S.G) ◁ S.e.inv) ≫
        (𝟙 ((S.F ≫ S.G) ≫ S.F ≫ S.G) ⊗≫ S.F ◁ S.r ▷ S.G ⊗≫ 𝟙 (S.F ≫ S.G))) ⊗≫
        S.r ▷ S.G ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; unfold act; bicategory

/-- The section, carried to `G`, is a section of the action. -/
def lift : S.G ⟶ S.G ≫ tX :=
  (λ_ S.G).inv ≫ S.s ▷ S.G ⊗≫ S.G ◁ S.e.hom

/-- `lift` is a section of `act`. -/
theorem lift_act : S.lift ≫ S.act = 𝟙 _ := by
  calc _ = (λ_ S.G).inv ≫ S.s ▷ S.G ⊗≫ S.G ◁ (S.e.hom ≫ S.e.inv) ⊗≫
        S.r ▷ S.G ≫ (λ_ S.G).hom := by unfold lift act; bicategory
    _ = (λ_ S.G).inv ≫ (S.s ≫ S.r) ▷ S.G ≫ (λ_ S.G).hom := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [S.s_r]; simp

/-- A 2-morphism into endomorphisms of `Z` is determined by its composite with `G`. -/
theorem eq_of_whiskerRight {W : D} {p q : W ⟶ Z} {x y : p ⟶ q} (h : x ▷ S.G = y ▷ S.G) :
    x = y := by
  have key : ∀ z : p ⟶ q, z = (ρ_ p).inv ≫ p ◁ S.s ≫ (α_ _ _ _).inv ≫
      (z ▷ S.G) ▷ S.F ≫ (α_ _ _ _).hom ≫ q ◁ S.r ≫ (ρ_ q).hom := by
    intro z
    symm
    calc _ = (ρ_ p).inv ≫ (p ◁ S.s ≫ z ▷ (S.G ≫ S.F)) ≫ q ◁ S.r ≫ (ρ_ q).hom := by
          bicategory
      _ = (ρ_ p).inv ≫ z ▷ 𝟙 Z ≫ q ◁ (S.s ≫ S.r) ≫ (ρ_ q).hom := by
          rw [whisker_exchange]; simp
      _ = _ := by rw [S.s_r]; simp
  rw [key x, key y, h]

variable {tZ : Z ⟶ Z} {c : tX ≫ tX ≅ tX ≫ tX} (σ : S.G ≫ tX ≅ tZ ≫ S.G)

/-- The augmentation of `Z`. -/
def aug : tZ ⟶ 𝟙 Z :=
  (ρ_ tZ).inv ≫ tZ ◁ S.s ⊗≫ (σ.inv ≫ S.act) ▷ S.F ≫ S.r

variable (hnat : IsNatural (pasteSquare σ c) σ S.act) (hcomm : c.inv ≫ μX = μX)

include hnat in
/-- The action commutes with the inverse squares. -/
theorem inv_act : tZ ◁ S.act ≫ σ.inv = (pasteSquare σ c).inv ≫ S.act ▷ tX := by
  rw [← cancel_mono σ.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hnat, Iso.inv_hom_id_assoc]

include hcomm in
/-- Acting after the inverse of the pasted square is acting twice. -/
theorem paste_inv_act :
    (pasteSquare σ c).inv ≫ S.act ▷ tX ≫ S.act =
      (α_ _ _ _).inv ≫ σ.inv ▷ tX ≫ S.act ▷ tX ≫ S.act := by
  rw [S.act_mul]
  simp only [pasteSquare, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, hcomm]

include hnat hcomm in
/-- On `G` the augmentation is the action. -/
theorem aug_whiskerRight : S.aug σ ▷ S.G ≫ (λ_ S.G).hom = σ.inv ≫ S.act := by
  calc _ = 𝟙 _ ⊗≫ tZ ◁ S.s ▷ S.G ⊗≫ (σ.inv ≫ S.act) ▷ (S.F ≫ S.G) ⊗≫
        S.r ▷ S.G ≫ (λ_ S.G).hom := by unfold aug; bicategory
    _ = 𝟙 _ ⊗≫ tZ ◁ S.s ▷ S.G ⊗≫ (σ.inv ≫ S.act) ▷ (S.F ≫ S.G) ⊗≫
        S.G ◁ (S.e.hom ≫ S.e.inv) ⊗≫ S.r ▷ S.G ≫ (λ_ S.G).hom := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tZ ◁ S.s ▷ S.G ⊗≫ ((σ.inv ≫ S.act) ▷ (S.F ≫ S.G) ≫ S.G ◁ S.e.hom) ≫
        S.act := by unfold act; bicategory
    _ = tZ ◁ S.lift ≫ ((α_ _ _ _).inv ≫ σ.inv ▷ tX ≫ S.act ▷ tX ≫ S.act) := by
        rw [← whisker_exchange]; unfold lift; bicategory
    _ = tZ ◁ S.lift ≫ tZ ◁ S.act ≫ σ.inv ≫ S.act := by
        rw [← S.paste_inv_act σ hcomm, reassoc_of% S.inv_act σ hnat]
    _ = _ := by rw [← Bicategory.whiskerLeft_comp_assoc, S.lift_act]; simp

variable {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ} (hσ : IsMonadNatural μZ ηZ μX ηX σ)

include hnat hcomm hσ in
/-- The augmentation is an algebra augmentation. -/
theorem isAlgebra : IsAlgebra μZ ηZ (S.aug σ) := by
  have e := S.aug_whiskerRight σ hnat hcomm
  constructor
  · refine S.eq_of_whiskerRight ((cancel_mono (λ_ S.G).hom).1 ?_)
    rw [comp_whiskerRight, Category.assoc, e, id_whiskerRight, Category.id_comp]
    have h : ηZ ▷ S.G ≫ σ.inv = (λ_ S.G).hom ≫ (ρ_ S.G).inv ≫ S.G ◁ ηX := by
      rw [← cancel_mono σ.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hσ.one,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h, S.act_one, Iso.inv_hom_id, Category.comp_id]
  · refine S.eq_of_whiskerRight ((cancel_mono (λ_ S.G).hom).1 ?_)
    have h : μZ ▷ S.G ≫ σ.inv = (α_ tZ tZ S.G).hom ≫ tZ ◁ σ.inv ≫ (α_ tZ S.G tX).inv ≫
        σ.inv ▷ tX ≫ (α_ S.G tX tX).hom ≫ S.G ◁ μX := by
      rw [← cancel_mono σ.hom]
      simp [hσ.mul]
    rw [comp_whiskerRight, Category.assoc, e, reassoc_of% h]
    calc _ = (α_ tZ tZ S.G).hom ≫ tZ ◁ σ.inv ≫
          ((α_ tZ S.G tX).inv ≫ σ.inv ▷ tX ≫ (α_ S.G tX tX).hom ≫ S.G ◁ μX ≫ S.act) := by
          rfl
      _ = (α_ tZ tZ S.G).hom ≫ tZ ◁ σ.inv ≫ tZ ◁ S.act ≫ σ.inv ≫ S.act := by
          rw [← S.act_mul, ← S.paste_inv_act σ hcomm, reassoc_of% S.inv_act σ hnat]
      _ = (α_ tZ tZ S.G).hom ≫ tZ ◁ (σ.inv ≫ S.act) ≫ (σ.inv ≫ S.act) := by simp
      _ = _ := by rw [← e]; bicategory

end Splitting

end HigherFusion.Reduction
