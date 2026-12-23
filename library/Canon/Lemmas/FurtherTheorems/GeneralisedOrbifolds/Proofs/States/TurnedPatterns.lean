/-
The identities of the turned patterns with any colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.ClosingMaps
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose

/-!
# The identities of the turned patterns

In a turned pattern three coupons, of which the outer ones have crossed bent legs, stand against
two, one of them with bent legs.  Maps on the lines pass both sides.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.turnedThree`, `turnedTwo`: the two sides.
* `FurtherTheorems.GeneralisedOrbifolds.turnedBackThree`, `turnedBackTwo`: the two sides, the other way
  up.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.turnedThree_map` and its partners: maps on the lines.
-/

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (ov : Bool)
  {A B E F G Q R S V Z Q' R' Z' : C} {A₂ B₂ E₂ F₂ G₂ Q₂ R₂ S₂ V₂ Z₂ Q₂' R₂' Z₂' : C}

/-- Three coupons of a turned pattern, the outer ones with crossed bent legs. -/
def turnedThree (eR : R ⊗ R' ⟶ 𝟙_ C) (cZ : 𝟙_ C ⟶ Z ⊗ Z') (eZ : Z ⊗ Z' ⟶ 𝟙_ C)
    (cQ : 𝟙_ C ⟶ Q ⊗ Q') (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F) (f₄ : F ⊗ Q ⟶ B ⊗ Z) :
    E ⊗ (R' ⊗ S) ⟶ A ⊗ (B ⊗ Q') :=
  𝟙 _ ⊗≫ closeCrossed (crossLeftwards ov R' Z').hom eR cZ f₁ ▷ S ⊗≫
    G ◁ (crossLeftwards ov S Z').hom ⊗≫ f₃ ▷ Z' ⊗≫
      A ◁ closeCrossed (crossLeftwards (!ov) Z' Q').hom eZ cQ f₄ ⊗≫ 𝟙 _

theorem turnedThree_eq (eR : R ⊗ R' ⟶ 𝟙_ C) (cZ : 𝟙_ C ⟶ Z ⊗ Z') (eZ : Z ⊗ Z' ⟶ 𝟙_ C)
    (cQ : 𝟙_ C ⟶ Q ⊗ Q') (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F) (f₄ : F ⊗ Q ⟶ B ⊗ Z) :
    turnedThree ov eR cZ eZ cQ f₁ f₃ f₄ =
      (α_ E R' S).inv ≫ closeCrossed (crossLeftwards ov R' Z').hom eR cZ f₁ ▷ S ≫
        (α_ G Z' S).hom ≫ G ◁ (crossLeftwards ov S Z').hom ≫ (α_ G S Z').inv ≫ f₃ ▷ Z' ≫
          (α_ A F Z').hom ≫ A ◁ closeCrossed (crossLeftwards (!ov) Z' Q').hom eZ cQ f₄ := by
  rw [turnedThree]
  monoidal

omit [BraidedCategory C] in
/-- Two coupons of a turned pattern, the first one with bent legs. -/
def turnedTwo (eR : R' ⊗ R ⟶ 𝟙_ C) (cQ : 𝟙_ C ⟶ Q ⊗ Q') (f₅ : S ⊗ Q ⟶ R ⊗ V)
    (f₆ : E ⊗ V ⟶ A ⊗ B) : E ⊗ (R' ⊗ S) ⟶ A ⊗ (B ⊗ Q') :=
  𝟙 _ ⊗≫ E ◁ bendTop eR cQ f₅ ⊗≫ f₆ ▷ Q' ⊗≫ 𝟙 _

omit [BraidedCategory C] in
theorem turnedTwo_eq (eR : R' ⊗ R ⟶ 𝟙_ C) (cQ : 𝟙_ C ⟶ Q ⊗ Q') (f₅ : S ⊗ Q ⟶ R ⊗ V)
    (f₆ : E ⊗ V ⟶ A ⊗ B) : turnedTwo eR cQ f₅ f₆ =
      E ◁ bendTop eR cQ f₅ ≫ (α_ E V Q').inv ≫ f₆ ▷ Q' ≫ (α_ A B Q').hom := by
  rw [turnedTwo]
  monoidal

/-- Maps pass a crossing. -/
theorem tensorHom_crossLeftwards (p : R ⟶ R₂) (q : S ⟶ S₂) :
    (q ⊗ₘ p) ≫ (crossLeftwards ov R₂ S₂).hom = (crossLeftwards ov R S).hom ≫ (p ⊗ₘ q) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, crossLeftwards_naturality,
    ← Category.assoc, crossLeftwards_natural_snd, Category.assoc, MonoidalCategory.tensorHom_def']

/-- Maps on the lines pass three coupons of a turned pattern. -/
theorem turnedThree_map {eR : R ⊗ R' ⟶ 𝟙_ C} {cZ : 𝟙_ C ⟶ Z ⊗ Z'} {eZ : Z ⊗ Z' ⟶ 𝟙_ C}
    {cQ : 𝟙_ C ⟶ Q ⊗ Q'} {f₁ : E ⊗ Z ⟶ G ⊗ R} {f₃ : G ⊗ S ⟶ A ⊗ F} {f₄ : F ⊗ Q ⟶ B ⊗ Z}
    {eR₂ : R₂ ⊗ R₂' ⟶ 𝟙_ C} {cZ₂ : 𝟙_ C ⟶ Z₂ ⊗ Z₂'} {eZ₂ : Z₂ ⊗ Z₂' ⟶ 𝟙_ C}
    {cQ₂ : 𝟙_ C ⟶ Q₂ ⊗ Q₂'} {g₁ : E₂ ⊗ Z₂ ⟶ G₂ ⊗ R₂} {g₃ : G₂ ⊗ S₂ ⟶ A₂ ⊗ F₂}
    {g₄ : F₂ ⊗ Q₂ ⟶ B₂ ⊗ Z₂} {a : A ⟶ A₂} {b : B ⟶ B₂} {e : E ⟶ E₂} {f : F ⟶ F₂} {g : G ⟶ G₂}
    {q : Q ⟶ Q₂} {r : R ⟶ R₂} {s : S ⟶ S₂} {z z₀ : Z ⟶ Z₂} {q' : Q' ⟶ Q₂'} {r' : R' ⟶ R₂'}
    {z' : Z' ⟶ Z₂'} (hR : (r ⊗ₘ r') ≫ eR₂ = eR) (hZ : cZ ≫ (z ⊗ₘ z') = cZ₂)
    (hZ₀ : (z₀ ⊗ₘ z') ≫ eZ₂ = eZ) (hQ : cQ ≫ (q ⊗ₘ q') = cQ₂)
    (h₁ : (e ⊗ₘ z) ≫ g₁ = f₁ ≫ (g ⊗ₘ r)) (h₃ : (g ⊗ₘ s) ≫ g₃ = f₃ ≫ (a ⊗ₘ f))
    (h₄ : (f ⊗ₘ q) ≫ g₄ = f₄ ≫ (b ⊗ₘ z₀)) :
    (e ⊗ₘ (r' ⊗ₘ s)) ≫ turnedThree ov eR₂ cZ₂ eZ₂ cQ₂ g₁ g₃ g₄ =
      turnedThree ov eR cZ eZ cQ f₁ f₃ f₄ ≫ (a ⊗ₘ (b ⊗ₘ q')) := by
  have k₁ := closeCrossed_map (tensorHom_crossLeftwards ov r' z') hR hZ h₁
  have k₂ := tensorHom_crossLeftwards ov s z'
  have k₄ := closeCrossed_map (tensorHom_crossLeftwards (!ov) z' q') hZ₀ hQ h₄
  rw [turnedThree_eq, turnedThree_eq, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, k₁, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, k₂,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, h₃, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft, k₄, ← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc]

/-- The line between the closed coupons may have any dual. -/
theorem turnedThree_line {eR : R ⊗ R' ⟶ 𝟙_ C} {cZ : 𝟙_ C ⟶ Z ⊗ Z'} {eZ : Z ⊗ Z' ⟶ 𝟙_ C}
    {cQ : 𝟙_ C ⟶ Q ⊗ Q'} {f₁ : E ⊗ Z ⟶ G ⊗ R} {f₃ : G ⊗ S ⟶ A ⊗ F} {f₄ : F ⊗ Q ⟶ B ⊗ Z}
    {cZ₂ : 𝟙_ C ⟶ Z ⊗ Z₂'} {eZ₂ : Z ⊗ Z₂' ⟶ 𝟙_ C} {z : Z' ⟶ Z₂'} (hZ : cZ ≫ Z ◁ z = cZ₂)
    (hZ₀ : Z ◁ z ≫ eZ₂ = eZ) :
    turnedThree ov eR cZ₂ eZ₂ cQ f₁ f₃ f₄ = turnedThree ov eR cZ eZ cQ f₁ f₃ f₄ := by
  have h := turnedThree_map ov (eR := eR) (eR₂ := eR) (cQ := cQ) (cQ₂ := cQ) (f₁ := f₁) (g₁ := f₁)
    (f₃ := f₃) (g₃ := f₃) (f₄ := f₄) (g₄ := f₄) (a := 𝟙 A) (b := 𝟙 B) (e := 𝟙 E) (f := 𝟙 F)
    (g := 𝟙 G) (q := 𝟙 Q) (r := 𝟙 R) (s := 𝟙 S) (z := 𝟙 Z) (z₀ := 𝟙 Z) (q' := 𝟙 Q') (r' := 𝟙 R')
    (by simp) (by simpa using hZ) (by simpa using hZ₀) (by simp) (by simp) (by simp) (by simp)
  simpa using h

omit [BraidedCategory C] in
/-- Maps on the lines pass two coupons of a turned pattern. -/
theorem turnedTwo_map {eR : R' ⊗ R ⟶ 𝟙_ C} {cQ : 𝟙_ C ⟶ Q ⊗ Q'} {f₅ : S ⊗ Q ⟶ R ⊗ V}
    {f₆ : E ⊗ V ⟶ A ⊗ B} {eR₂ : R₂' ⊗ R₂ ⟶ 𝟙_ C} {cQ₂ : 𝟙_ C ⟶ Q₂ ⊗ Q₂'}
    {g₅ : S₂ ⊗ Q₂ ⟶ R₂ ⊗ V₂} {g₆ : E₂ ⊗ V₂ ⟶ A₂ ⊗ B₂} {a : A ⟶ A₂} {b : B ⟶ B₂} {e : E ⟶ E₂}
    {q : Q ⟶ Q₂} {r : R ⟶ R₂} {s : S ⟶ S₂} {v : V ⟶ V₂} {q' : Q' ⟶ Q₂'} {r' : R' ⟶ R₂'}
    (hR : (r' ⊗ₘ r) ≫ eR₂ = eR) (hQ : cQ ≫ (q ⊗ₘ q') = cQ₂)
    (h₅ : (s ⊗ₘ q) ≫ g₅ = f₅ ≫ (r ⊗ₘ v)) (h₆ : (e ⊗ₘ v) ≫ g₆ = f₆ ≫ (a ⊗ₘ b)) :
    (e ⊗ₘ (r' ⊗ₘ s)) ≫ turnedTwo eR₂ cQ₂ g₅ g₆ = turnedTwo eR cQ f₅ f₆ ≫ (a ⊗ₘ (b ⊗ₘ q')) := by
  have k := bendTop_map hR hQ h₅
  rw [turnedTwo_eq, turnedTwo_eq, tensorHom_comp_whiskerLeft_assoc, k,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, h₆, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality]
  simp only [Category.assoc]

/-! ### The other way up -/

/-- Three coupons of a turned pattern, the outer ones with crossed bent legs, the other way up. -/
def turnedBackThree (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (cZ : 𝟙_ C ⟶ Z ⊗ Z') (eZ : Z ⊗ Z' ⟶ 𝟙_ C)
    (cR : 𝟙_ C ⟶ R ⊗ R') (f₄ : B ⊗ Z ⟶ F ⊗ Q) (f₃ : A ⊗ F ⟶ G ⊗ S) (f₁ : G ⊗ R ⟶ E ⊗ Z) :
    A ⊗ (B ⊗ Q') ⟶ E ⊗ (R' ⊗ S) :=
  𝟙 _ ⊗≫ A ◁ closeCrossed (crossLeftwards (!ov) Q' Z').hom eQ cZ f₄ ⊗≫ f₃ ▷ Z' ⊗≫
    G ◁ (crossLeftwards ov Z' S).hom ⊗≫
      closeCrossed (crossLeftwards ov Z' R').hom eZ cR f₁ ▷ S ⊗≫ 𝟙 _

theorem turnedBackThree_eq (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (cZ : 𝟙_ C ⟶ Z ⊗ Z') (eZ : Z ⊗ Z' ⟶ 𝟙_ C)
    (cR : 𝟙_ C ⟶ R ⊗ R') (f₄ : B ⊗ Z ⟶ F ⊗ Q) (f₃ : A ⊗ F ⟶ G ⊗ S) (f₁ : G ⊗ R ⟶ E ⊗ Z) :
    turnedBackThree ov eQ cZ eZ cR f₄ f₃ f₁ =
      A ◁ closeCrossed (crossLeftwards (!ov) Q' Z').hom eQ cZ f₄ ≫ (α_ A F Z').inv ≫ f₃ ▷ Z' ≫
        (α_ G S Z').hom ≫ G ◁ (crossLeftwards ov Z' S).hom ≫ (α_ G Z' S).inv ≫
          closeCrossed (crossLeftwards ov Z' R').hom eZ cR f₁ ▷ S ≫ (α_ E R' S).hom := by
  rw [turnedBackThree]
  monoidal

omit [BraidedCategory C] in
/-- Two coupons of a turned pattern, the second one with bent legs, the other way up. -/
def turnedBackTwo (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (cR : 𝟙_ C ⟶ R' ⊗ R) (f₆ : A ⊗ B ⟶ E ⊗ V)
    (f₅ : R ⊗ V ⟶ S ⊗ Q) : A ⊗ (B ⊗ Q') ⟶ E ⊗ (R' ⊗ S) :=
  𝟙 _ ⊗≫ f₆ ▷ Q' ⊗≫ E ◁ bendBottom eQ cR f₅ ⊗≫ 𝟙 _

omit [BraidedCategory C] in
theorem turnedBackTwo_eq (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (cR : 𝟙_ C ⟶ R' ⊗ R) (f₆ : A ⊗ B ⟶ E ⊗ V)
    (f₅ : R ⊗ V ⟶ S ⊗ Q) : turnedBackTwo eQ cR f₆ f₅ =
      (α_ A B Q').inv ≫ f₆ ▷ Q' ≫ (α_ E V Q').hom ≫ E ◁ bendBottom eQ cR f₅ := by
  rw [turnedBackTwo]
  monoidal

/-- Maps on the lines pass three coupons of a turned pattern, the other way up. -/
theorem turnedBackThree_map {eQ : Q ⊗ Q' ⟶ 𝟙_ C} {cZ : 𝟙_ C ⟶ Z ⊗ Z'} {eZ : Z ⊗ Z' ⟶ 𝟙_ C}
    {cR : 𝟙_ C ⟶ R ⊗ R'} {f₄ : B ⊗ Z ⟶ F ⊗ Q} {f₃ : A ⊗ F ⟶ G ⊗ S} {f₁ : G ⊗ R ⟶ E ⊗ Z}
    {eQ₂ : Q₂ ⊗ Q₂' ⟶ 𝟙_ C} {cZ₂ : 𝟙_ C ⟶ Z₂ ⊗ Z₂'} {eZ₂ : Z₂ ⊗ Z₂' ⟶ 𝟙_ C}
    {cR₂ : 𝟙_ C ⟶ R₂ ⊗ R₂'} {g₄ : B₂ ⊗ Z₂ ⟶ F₂ ⊗ Q₂} {g₃ : A₂ ⊗ F₂ ⟶ G₂ ⊗ S₂}
    {g₁ : G₂ ⊗ R₂ ⟶ E₂ ⊗ Z₂} {a : A ⟶ A₂} {b : B ⟶ B₂} {e : E ⟶ E₂} {f : F ⟶ F₂} {g : G ⟶ G₂}
    {q : Q ⟶ Q₂} {r : R ⟶ R₂} {s : S ⟶ S₂} {z z₀ : Z ⟶ Z₂} {q' : Q' ⟶ Q₂'} {r' : R' ⟶ R₂'}
    {z' : Z' ⟶ Z₂'} (hQ : (q ⊗ₘ q') ≫ eQ₂ = eQ) (hZ : cZ ≫ (z ⊗ₘ z') = cZ₂)
    (hZ₀ : (z₀ ⊗ₘ z') ≫ eZ₂ = eZ) (hR : cR ≫ (r ⊗ₘ r') = cR₂)
    (h₄ : (b ⊗ₘ z) ≫ g₄ = f₄ ≫ (f ⊗ₘ q)) (h₃ : (a ⊗ₘ f) ≫ g₃ = f₃ ≫ (g ⊗ₘ s))
    (h₁ : (g ⊗ₘ r) ≫ g₁ = f₁ ≫ (e ⊗ₘ z₀)) :
    (a ⊗ₘ (b ⊗ₘ q')) ≫ turnedBackThree ov eQ₂ cZ₂ eZ₂ cR₂ g₄ g₃ g₁ =
      turnedBackThree ov eQ cZ eZ cR f₄ f₃ f₁ ≫ (e ⊗ₘ (r' ⊗ₘ s)) := by
  have k₁ := closeCrossed_map (tensorHom_crossLeftwards ov z' r') hZ₀ hR h₁
  have k₂ := tensorHom_crossLeftwards ov z' s
  have k₄ := closeCrossed_map (tensorHom_crossLeftwards (!ov) q' z') hQ hZ h₄
  rw [turnedBackThree_eq, turnedBackThree_eq, tensorHom_comp_whiskerLeft_assoc, k₄,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, h₃, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, k₂,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, k₁, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality]
  simp only [Category.assoc]

/-- The line between the closed coupons may have any dual, the other way up. -/
theorem turnedBackThree_line {eQ : Q ⊗ Q' ⟶ 𝟙_ C} {cZ : 𝟙_ C ⟶ Z ⊗ Z'} {eZ : Z ⊗ Z' ⟶ 𝟙_ C}
    {cR : 𝟙_ C ⟶ R ⊗ R'} {f₄ : B ⊗ Z ⟶ F ⊗ Q} {f₃ : A ⊗ F ⟶ G ⊗ S} {f₁ : G ⊗ R ⟶ E ⊗ Z}
    {cZ₂ : 𝟙_ C ⟶ Z ⊗ Z₂'} {eZ₂ : Z ⊗ Z₂' ⟶ 𝟙_ C} {z : Z' ⟶ Z₂'} (hZ : cZ ≫ Z ◁ z = cZ₂)
    (hZ₀ : Z ◁ z ≫ eZ₂ = eZ) :
    turnedBackThree ov eQ cZ₂ eZ₂ cR f₄ f₃ f₁ = turnedBackThree ov eQ cZ eZ cR f₄ f₃ f₁ := by
  have h := turnedBackThree_map ov (eQ := eQ) (eQ₂ := eQ) (cR := cR) (cR₂ := cR) (f₁ := f₁)
    (g₁ := f₁) (f₃ := f₃) (g₃ := f₃) (f₄ := f₄) (g₄ := f₄) (a := 𝟙 A) (b := 𝟙 B) (e := 𝟙 E)
    (f := 𝟙 F) (g := 𝟙 G) (q := 𝟙 Q) (r := 𝟙 R) (s := 𝟙 S) (z := 𝟙 Z) (z₀ := 𝟙 Z) (q' := 𝟙 Q')
    (r' := 𝟙 R') (by simp) (by simpa using hZ) (by simpa using hZ₀) (by simp) (by simp) (by simp)
    (by simp)
  simpa using h

omit [BraidedCategory C] in
/-- Maps on the lines pass two coupons of a turned pattern, the other way up. -/
theorem turnedBackTwo_map {eQ : Q ⊗ Q' ⟶ 𝟙_ C} {cR : 𝟙_ C ⟶ R' ⊗ R} {f₆ : A ⊗ B ⟶ E ⊗ V}
    {f₅ : R ⊗ V ⟶ S ⊗ Q} {eQ₂ : Q₂ ⊗ Q₂' ⟶ 𝟙_ C} {cR₂ : 𝟙_ C ⟶ R₂' ⊗ R₂}
    {g₆ : A₂ ⊗ B₂ ⟶ E₂ ⊗ V₂} {g₅ : R₂ ⊗ V₂ ⟶ S₂ ⊗ Q₂} {a : A ⟶ A₂} {b : B ⟶ B₂} {e : E ⟶ E₂}
    {q : Q ⟶ Q₂} {r : R ⟶ R₂} {s : S ⟶ S₂} {v : V ⟶ V₂} {q' : Q' ⟶ Q₂'} {r' : R' ⟶ R₂'}
    (hQ : (q ⊗ₘ q') ≫ eQ₂ = eQ) (hR : cR ≫ (r' ⊗ₘ r) = cR₂)
    (h₆ : (a ⊗ₘ b) ≫ g₆ = f₆ ≫ (e ⊗ₘ v)) (h₅ : (r ⊗ₘ v) ≫ g₅ = f₅ ≫ (s ⊗ₘ q)) :
    (a ⊗ₘ (b ⊗ₘ q')) ≫ turnedBackTwo eQ₂ cR₂ g₆ g₅ =
      turnedBackTwo eQ cR f₆ f₅ ≫ (e ⊗ₘ (r' ⊗ₘ s)) := by
  have k := bendBottom_map hQ hR h₅
  rw [turnedBackTwo_eq, turnedBackTwo_eq, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, h₆, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft, k, ← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc]

end FurtherTheorems.GeneralisedOrbifolds
