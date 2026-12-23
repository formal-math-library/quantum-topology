/-
The joining of two chords as a product of the factors turned to run alike.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.NeutralLaws

/-!
# The normal form of a joining

A factor is turned by a flip when its chord meets the maximum with the wrong end, the factors are
multiplied, and the product is turned back when the far ends stand in the opposite order.  So all
six joinings are one formula, and a turn meeting the turn back cancels.

## Main definitions

* `RibbonData.turn`, `RibbonData.turnBack`: the flip or nothing.

## Main results

* `RibbonData.mergeMap_eq`: the normal form of a joining.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X]

namespace RibbonData

variable (K : RibbonData X)

/-- The turn of a factor: the flip of the lower sense, or nothing. -/
def turn (t : Bool) : X ⟶ X :=
  bif t then K.flipMap false else 𝟙 X

/-- The turn back of a factor: the flip of the upper sense, or nothing. -/
def turnBack (t : Bool) : X ⟶ X :=
  bif t then K.flipMap true else 𝟙 X

/-- Turning back undoes turning. -/
theorem turnBack_turn (t : Bool) : K.turnBack t ≫ K.turn t = 𝟙 X := by
  cases t
  · simp [turn, turnBack]
  · exact K.flipMap_not true

/-- The inverse ribbon morphism commutes with the antipode. -/
theorem ribbonInv_antipode : K.ribbon.inv ≫ 𝒮[X] = 𝒮[X] ≫ K.ribbon.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, K.ribbon_antipode]

/-- A ribbon morphism turns the flip of the upper sense into the antipode. -/
theorem ribbon_flipMap_true : K.ribbon.hom ≫ K.flipMap true = 𝒮[X] := by
  simp [flipMap, reassoc_of% K.ribbon_antipode]

/-- A turned first factor, multiplied. -/
theorem flip_mul_left :
    K.flipMap false ▷ X ≫ μ[X] = K.antiInv ▷ X ≫ μ[X] ≫ K.ribbon.hom := by
  simp only [flipMap, cond_false]
  rw [K.ribbon_antiInv, comp_whiskerRight, Category.assoc, K.ribbon_mul]

/-- A turned second factor, multiplied. -/
theorem flip_mul_right :
    X ◁ K.flipMap false ≫ μ[X] = X ◁ K.antiInv ≫ μ[X] ≫ K.ribbon.hom := by
  simp only [flipMap, cond_false]
  rw [K.ribbon_antiInv, MonoidalCategory.whiskerLeft_comp, Category.assoc, K.mul_ribbon]

/-- A turned first factor, multiplied and turned back. -/
theorem flip_mul_left_back :
    K.flipMap false ▷ X ≫ μ[X] ≫ K.flipMap true = X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X] := by
  rw [reassoc_of% K.flip_mul_left, K.ribbon_flipMap_true, HopfObj.mul_antipode, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, K.antiInv_antipode, Category.id_comp, id_tensorHom]

/-- A turned second factor, multiplied and turned back. -/
theorem flip_mul_right_back :
    X ◁ K.flipMap false ≫ μ[X] ≫ K.flipMap true = rightAct X := by
  rw [reassoc_of% K.flip_mul_right, K.ribbon_flipMap_true, HopfObj.mul_antipode, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, K.antiInv_antipode, Category.id_comp, tensorHom_id,
    BraidedCategory.braiding_naturality_left_assoc, rightAct]

/-- Two turned factors, multiplied and turned back. -/
theorem flip_mul_flip_back :
    (K.flipMap false ⊗ₘ K.flipMap false) ≫ μ[X] ≫ K.flipMap true =
      (β_ X X).hom ≫ μ[X] ≫ K.ribbon.hom := by
  rw [tensorHom_def, Category.assoc, K.flip_mul_right_back, rightAct,
    BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [flipMap, cond_false, Category.assoc, K.antiInv_antipode, Category.comp_id]
  rw [K.mul_ribbon]

/-- The normal form of a joining. -/
theorem mergeMap_eq {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) :
    K.mergeMap i a b = (K.turn (decide (a.1 = i)) ⊗ₘ K.turn (decide (b.2 = i + 1))) ≫ μ[X] ≫
      K.turnBack (decide (farEnd b (i + 1) < farEnd a i)) := by
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  simp only [Has] at ha hb
  rcases ha with h | h <;> rcases hb with h' | h'
  · rw [decide_eq_true h, decide_eq_false (show b.2 ≠ i + 1 by omega), show farEnd a i = a.2 from if_pos h,
      show farEnd b (i + 1) = b.2 from if_pos h']
    simp only [mergeMap, if_pos h, if_pos h', turn, cond_true, cond_false, tensorHom_id]
    by_cases e : a.2 < b.2
    · rw [if_pos e, decide_eq_false (by omega), turnBack, cond_false, Category.comp_id,
        K.flip_mul_left]
    · rw [if_neg e, decide_eq_true (by omega), turnBack, cond_true, K.flip_mul_left_back]
  · rw [decide_eq_true h, decide_eq_true h', show farEnd a i = a.2 from if_pos h,
      show farEnd b (i + 1) = b.1 from if_neg (by omega), decide_eq_true (by omega)]
    simp only [mergeMap, if_pos h, if_neg (show b.1 ≠ i + 1 by omega), turn, turnBack, cond_true]
    rw [K.flip_mul_flip_back]
  · rw [decide_eq_false (show a.1 ≠ i by omega), decide_eq_false (show b.2 ≠ i + 1 by omega),
      show farEnd a i = a.1 from if_neg (by omega), show farEnd b (i + 1) = b.2 from if_pos h',
      decide_eq_false (by omega)]
    simp [mergeMap, show a.1 ≠ i by omega, h', turn, turnBack]
  · rw [decide_eq_false (show a.1 ≠ i by omega), decide_eq_true h',
      show farEnd a i = a.1 from if_neg (by omega),
      show farEnd b (i + 1) = b.1 from if_neg (by omega)]
    simp only [mergeMap, if_neg (show a.1 ≠ i by omega), if_neg (show b.1 ≠ i + 1 by omega),
      turn, cond_true, cond_false, id_tensorHom]
    by_cases e : a.1 < b.1
    · rw [if_pos e, decide_eq_false (by omega), turnBack, cond_false, Category.comp_id,
        K.flip_mul_right]
    · rw [if_neg e, decide_eq_true (by omega), turnBack, cond_true, K.flip_mul_right_back]

end RibbonData

end HandleCalculus.FreeBP
