import Canon.Lemmas.Bicategory.Companions.Monoidal
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Equalities as companions

In every bicategory the equalities of objects are tight morphisms: the companion of an equality is
`eqToHom`, and two 1-morphisms that are equal over equalities of their ends span a square.  With
any tensor product these companions are compatible, so a tensor product that is associative and
unital up to equality makes a monoidal bicategory.

## Main definitions

* `CategoryTheory.Bicategory.equalityCompanions T`: the companions of a tensor product `T`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The square of two 1-morphisms that are equal over equalities of their ends. -/
def equalityCell {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (φ : a = a') (ψ : b = b')
    (h : HEq f g) : f ≫ eqToHom ψ ≅ eqToHom φ ≫ g := by
  subst φ ψ
  exact ρ_ f ≪≫ eqToIso (eq_of_heq h) ≪≫ (λ_ g).symm

/-- The comparison of the tensor product of two equalities with an equality. -/
def equalityTensorIso (T : B × B ⥤ᵖ B) {a a' b b' : B} (φ : a = a') (ψ : b = b') :
    T.map (eqToHom φ ×ₘ eqToHom ψ) ≅ eqToHom (congrArg₂ (fun x y => T.obj (x, y)) φ ψ) := by
  subst φ ψ
  exact T.mapId (a, b)

variable (B) in
/-- The companion system of equalities. -/
abbrev equalityCompanionSystem : Companions.{0, 0} B where
  Tight a b := PLift (a = b)
  refl _ := ⟨rfl⟩
  trans φ ψ := ⟨φ.down.trans ψ.down⟩
  refl_trans _ := rfl
  trans_refl _ := rfl
  trans_assoc _ _ _ := rfl
  companion φ := eqToHom φ.down
  unitIso _ := Iso.refl _
  compIso φ ψ := (eqToHomTransIso φ.down ψ.down).symm
  compIso_assoc := by
    rintro a b c d ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    simp
  unitIso_left := by
    rintro a b ⟨rfl⟩
    simp
  unitIso_right := by
    rintro a b ⟨rfl⟩
    simp
  Core _ _ := PUnit
  IsOver {_ _ _ _ f g} _ _ _ := HEq f g
  cell φ ψ _ h := equalityCell φ.down ψ.down h
  idCore _ := ⟨⟩
  isOver_idCore _ := HEq.rfl
  cell_idCore f := by simp [equalityCell, idNat]
  transCore _ _ := ⟨⟩
  isOver_transCore := HEq.trans
  cell_transCore := by
    rintro a b a' b' a'' b'' f g h ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ p q hp hq
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    simp [equalityCell, pasteNat]
  glueCore _ _ := ⟨⟩
  isOver_glueCore := by
    rintro a b c a' b' c' f g f' g' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ p q hp hq
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    rfl
  cell_glueCore := by
    rintro a b c a' b' c' f g f' g' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ p q hp hq
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    simp [equalityCell]
  unitCore _ _ _ := ⟨⟩
  isOver_unitCore := by
    rintro a a' ⟨rfl⟩
    rfl
  cell_unitCore := by
    rintro a a' ⟨rfl⟩
    simp [equalityCell]

/-- The companions of equalities with a tensor product. -/
abbrev equalityCompanions (T : B × B ⥤ᵖ B) : TensorCompanions.{0, 0} B where
  toCompanions := equalityCompanionSystem B
  tensor := T
  sumTight φ ψ := ⟨congrArg₂ (fun x y => T.obj (x, y)) φ.down ψ.down⟩
  sumTight_refl _ _ := rfl
  sumTight_trans _ _ _ _ := rfl
  sumIso φ ψ := equalityTensorIso T φ.down ψ.down
  sumIso_id a b := by
    change (T.mapId (a, b)).hom ≫ 𝟙 _ = T.map₂ (𝟙 (𝟙 (a, b))) ≫ (T.mapId (a, b)).hom ≫ 𝟙 _
    rw [T.map₂_id, Category.id_comp]
  sumIso_comp := by
    rintro a a' a'' b b' b'' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    change (T.mapComp (𝟙 (a, b)) (𝟙 (a, b))).hom ≫ (T.mapId (a, b)).hom ▷ T.map (𝟙 (a, b)) ≫
        𝟙 (T.obj (a, b)) ◁ (T.mapId (a, b)).hom ≫ (λ_ (𝟙 (T.obj (a, b)))).hom =
      T.map₂ (λ_ (𝟙 (a, b))).hom ≫ (T.mapId (a, b)).hom ≫ 𝟙 _
    simp [T.map₂_left_unitor]
  sumCore _ _ := ⟨⟩
  isOver_sumCore := by
    rintro a b a' b' c d c' d' f f' g g' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ p q hp hq
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    rfl
  cell_sumCore := by
    rintro a b a' b' c d c' d' f f' g g' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ p q hp hq
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    have h := mapId_naturality T (𝟙 (f ×ₘ g))
    simp only [T.map₂_id, Category.assoc] at h
    exact h

end CategoryTheory.Bicategory
