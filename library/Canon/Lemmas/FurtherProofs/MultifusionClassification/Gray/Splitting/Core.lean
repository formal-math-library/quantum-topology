/-
The linear 2-category of splittings of separable monads.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Hom
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# The 2-category of splittings

* `FurtherProofs.GrayCategories.Splitting.core B`: the 2-category of separable monads in a linear
  2-category and of the bimodules that are free on both sides.
* `FurtherProofs.GrayCategories.Splitting.whole x`: an object with the trivial monad.
* `FurtherProofs.GrayCategories.Splitting.total_eq`: equality of 2-morphisms with their ends.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories.Splitting

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {P Q R S : Splitting B}

namespace Hom

/-- The cell of a composite of 2-morphisms. -/
theorem comp_cell {F F' F'' : Hom P Q} (θ : F ⟶ F') (κ : F' ⟶ F'') :
    cell (θ ≫ κ).1 = cell θ.1 ++ cell κ.1 :=
  cell_comp θ.1 κ.1

/-- The cell of an identity. -/
theorem id_cell (F : Hom P Q) : cell (𝟙 F : F ⟶ F).1 = arr F.head * arr Q.fn := by
  rw [← arr_comp, ← F.car_eq]
  rfl

/-- Composites of equal 1-morphisms are equal. -/
theorem comp_heq {P' Q' R' : Splitting B} {F : Hom P Q} {F' : Hom P' Q'} {G : Hom Q R}
    {G' : Hom Q' R'} (hP : P = P') (hQ : Q = Q') (hR : R = R') (hF : F ≍ F') (hG : G ≍ G') :
    F.comp G ≍ F'.comp G' := by
  subst hP hQ hR hF hG
  rfl

/-- A sum that is carried to the target. -/
theorem push_add (G : Hom Q R) {w : B} {p q p' q' : w ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) (t t' : p' ⟶ q') : G.push hp hq (t + t') =
      G.push hp hq t + G.push hp hq t' := by
  simp only [push, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp,
    Preadditive.comp_add]

/-- A multiple that is carried to the target. -/
theorem push_smul (G : Hom Q R) {w : B} {p q p' q' : w ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) (c : k) (t : p' ⟶ q') : G.push hp hq (c • t) = c • G.push hp hq t := by
  simp only [push, LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The 2-morphisms between two 1-morphisms: the maps of bimodules. -/
def homs (F F' : Hom P Q) : Submodule k (F.car ⟶ F'.car) where
  carrier := {θ | IsMap F F' θ}
  zero_mem' := by
    refine ⟨(isRightLinear_iff F.car_eq F'.car_eq _).2 ?_,
      (isLeftLinear_iff F.lft_eq F'.lft_eq _).2 ?_⟩
    · have h := LocallyLinear.smul_whiskerRight (0 : k) (0 : F.car ⟶ F'.car) Q.fn
      rw [zero_smul, zero_smul] at h
      simp [h]
    · have h := LocallyLinear.whiskerLeft_smul (B := B) P.fn (0 : k) (0 : F.lft ⟶ F'.lft)
      rw [zero_smul, zero_smul] at h
      simp [h]
  add_mem' {θ θ'} h h' := by
    refine ⟨(isRightLinear_iff F.car_eq F'.car_eq _).2 ?_,
      (isLeftLinear_iff F.lft_eq F'.lft_eq _).2 ?_⟩
    · have h := (isRightLinear_iff F.car_eq F'.car_eq _).1 h.1
      have h' := (isRightLinear_iff F.car_eq F'.car_eq _).1 h'.1
      simp only [LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, h, h',
        Preadditive.comp_add]
    · have h := (isLeftLinear_iff F.lft_eq F'.lft_eq _).1 h.2
      have h' := (isLeftLinear_iff F.lft_eq F'.lft_eq _).1 h'.2
      simp only [LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, h, h',
        Preadditive.comp_add]
  smul_mem' c θ h := by
    refine ⟨(isRightLinear_iff F.car_eq F'.car_eq _).2 ?_,
      (isLeftLinear_iff F.lft_eq F'.lft_eq _).2 ?_⟩
    · have h := (isRightLinear_iff F.car_eq F'.car_eq _).1 h.1
      simp only [LocallyLinear.smul_whiskerRight, Linear.smul_comp, h, Linear.comp_smul]
    · have h := (isLeftLinear_iff F.lft_eq F'.lft_eq _).1 h.2
      simp only [LocallyLinear.whiskerLeft_smul, Linear.smul_comp, h, Linear.comp_smul]

instance : Preadditive (Hom P Q) where
  homGroup F F' := inferInstanceAs (AddCommGroup (homs F F'))
  add_comp _ _ _ θ θ' κ := Subtype.ext (Preadditive.add_comp _ _ _ θ.1 θ'.1 κ.1)
  comp_add _ _ _ θ κ κ' := Subtype.ext (Preadditive.comp_add _ _ _ θ.1 κ.1 κ'.1)

instance : Linear k (Hom P Q) where
  homModule F F' := inferInstanceAs (Module k (homs F F'))
  smul_comp _ _ _ c θ κ := Subtype.ext (Linear.smul_comp _ _ _ c θ.1 κ.1)
  comp_smul _ _ _ θ c κ := Subtype.ext (Linear.comp_smul _ _ _ θ.1 c κ.1)

end Hom

variable (B) in
/-- The 2-category of splittings. -/
def core : TwoCatCore.{w, u} k where
  Obj := Splitting B
  Hom := Hom
  homFinite P Q := ⟨fun F G => by
    have := (LocallyLinear.homFinite (k := k) P.obj Q.obj).finiteDimensional_hom F.car G.car
    exact inferInstanceAs (FiniteDimensional k (Hom.homs F G))⟩
  one := Hom.one
  mul := Hom.comp
  one_mul := Hom.one_comp
  mul_one := Hom.comp_one
  mul_assoc := Hom.comp_assoc
  left F _ _ κ := Hom.whiskerLeft F κ
  right := Hom.whiskerRight
  left_id F G := Subtype.ext (Bicategory.whiskerLeft_id F.head G.car)
  left_comp F _ _ _ κ κ' := Subtype.ext (Bicategory.whiskerLeft_comp F.head κ.1 κ'.1)
  right_id F G := Subtype.ext (G.push_id F.car_eq)
  right_comp {_ _ _ F F' F''} θ θ' G :=
    Subtype.ext (G.push_comp F.car_eq F'.car_eq F''.car_eq θ.1 θ'.1)
  left_add F _ _ κ κ' := Subtype.ext (LocallyLinear.whiskerLeft_add (k := k) F.head κ.1 κ'.1)
  left_smul F _ _ c κ := Subtype.ext (LocallyLinear.whiskerLeft_smul F.head c κ.1)
  right_add {_ _ _ F F'} θ θ' G := Subtype.ext (G.push_add F.car_eq F'.car_eq θ.1 θ'.1)
  right_smul {_ _ _ F F'} c θ G := Subtype.ext (G.push_smul F.car_eq F'.car_eq c θ.1)
  exchange := Hom.whisker_exchange
  one_left {P _ F F'} θ := Hom.heq_of_cell (Hom.one_comp F) (Hom.one_comp F') (by
    change cell (P.one ◁ θ.1) = _
    rw [cell_whiskerLeft, P.one_eq, arr_id_horiz])
  right_one {_ Q F F'} θ := Hom.heq_of_cell (Hom.comp_one F) (Hom.comp_one F') (by
    refine ((Hom.one Q).cell_push F.car_eq F'.car_eq θ.1).trans ?_
    change (arr F.head * arr Q.fn) ++ ((cell θ.1 * arr Q.one) ++ (arr F'.head * arr Q.fn)) = _
    rw [Q.one_eq, horiz_arr_id, ← arr_comp, ← arr_comp, vert_arr_of F'.car_eq.symm,
      arr_vert_of F.car_eq.symm])
  mul_left F G H H' κ := Hom.heq_of_cell (Hom.comp_assoc F G H) (Hom.comp_assoc F G H') (by
    change cell ((F.head ≫ G.head) ◁ κ.1) = cell (F.head ◁ (G.head ◁ κ.1))
    rw [cell_whiskerLeft, cell_whiskerLeft, cell_whiskerLeft, arr_comp, horiz_assoc])
  right_mul {_ _ _ _ F F'} θ G H := Hom.heq_of_cell (Hom.comp_assoc F G H).symm
    (Hom.comp_assoc F' G H).symm (by
    change cell ((G.comp H).push F.car_eq F'.car_eq θ.1) =
      cell (H.push (F.comp G).car_eq (F'.comp G).car_eq (G.push F.car_eq F'.car_eq θ.1))
    have h₁ : cell (G.push F.car_eq F'.car_eq θ.1) * arr H.tail =
        ((arr F.head * cell G.iso.inv) * arr H.tail) ++ (((cell θ.1 * arr G.tail) * arr H.tail) ++
          ((arr F'.head * cell G.iso.hom) * arr H.tail)) := by
      rw [Hom.cell_push, ← cell_whiskerLeft, ← cell_whiskerLeft, ← cell_whiskerRight,
        vert_horiz_arr_triple _ (by rw [F.car_eq, G.lft_eq, Strict.assoc]) _
          (by rw [F'.car_eq, G.lft_eq, Strict.assoc])]
    have h₂ : arr F.head * cell (G.comp H).iso.inv =
        (arr F.head * (arr G.head * cell H.iso.inv)) ++
          (arr F.head * (cell G.iso.inv * arr H.tail)) := by
      rw [Hom.cell_compIso_inv, ← cell_whiskerLeft, ← cell_whiskerRight,
        arr_horiz_vert_of _ _ (by rw [G.car_eq, H.lft_eq, Strict.assoc])]
    have h₃ : arr F'.head * cell (G.comp H).iso.hom =
        (arr F'.head * (cell G.iso.hom * arr H.tail)) ++
          (arr F'.head * (arr G.head * cell H.iso.hom)) := by
      rw [Hom.cell_compIso_hom, ← cell_whiskerLeft, ← cell_whiskerRight,
        arr_horiz_vert_of _ _ (by rw [G.car_eq, H.lft_eq, Strict.assoc])]
    rw [Hom.cell_push, Hom.cell_push, h₁, h₂, h₃]
    simp only [arr_comp, horiz_assoc, vert_assoc])
  left_right F G G' κ H := Hom.heq_of_cell (Hom.comp_assoc F G H) (Hom.comp_assoc F G' H) (by
    change cell (H.push (F.comp G).car_eq (F.comp G').car_eq (F.head ◁ κ.1)) =
      cell (F.head ◁ H.push G.car_eq G'.car_eq κ.1)
    rw [cell_whiskerLeft, Hom.cell_push, Hom.cell_push, ← cell_whiskerLeft G.head,
      ← cell_whiskerLeft G'.head, ← cell_whiskerRight κ.1,
      arr_horiz_vert_triple _ _ (by rw [G.car_eq, H.lft_eq, Strict.assoc]) _
        (by rw [G'.car_eq, H.lft_eq, Strict.assoc])]
    simp only [cell_whiskerLeft, cell_whiskerRight, arr_comp, horiz_assoc])

/-- Two 2-morphisms of splittings are equal, with their ends, if their ends and their cells are. -/
theorem total_eq {P' Q' : Splitting B} {F G : Hom P Q} {F' G' : Hom P' Q'} {θ : F ⟶ G}
    {θ' : F' ⟶ G'} (hP : P = P') (hQ : Q = Q') (hF : F ≍ F') (hG : G ≍ G')
    (h : cell θ.1 = cell θ'.1) : (core B).total θ = (core B).total θ' := by
  subst hP hQ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  rw [Subtype.ext (cell_injective h)]

/-- An object with the trivial monad. -/
abbrev whole (x : B) : Splitting B where
  obj := x
  one := 𝟙 x
  one_eq := rfl
  fn := 𝟙 x
  sq := 𝟙 x
  sq_eq := (Strict.id_comp _).symm
  unit := 𝟙 (𝟙 x)
  mul := 𝟙 (𝟙 x)
  unit_mul := by rw [arr_id_horiz, arr_vert]
  mul_unit := by rw [arr_id_horiz, arr_vert]
  mul_mul := rfl
  separable := ⟨𝟙 (𝟙 x), arr_vert _, by rw [arr_id_horiz], by rw [arr_id_horiz]⟩

end FurtherProofs.GrayCategories.Splitting
