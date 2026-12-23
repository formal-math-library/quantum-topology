/-
The chord operations of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Flip

/-!
# The chord operations of a BP Hopf algebra

The exchange, the flips and the six joinings, with the unit, integral element and form, counit and
coproduct turned outer copy first, satisfy the axioms of `OpsData`: every operation is passed by a
chord descending from above, and the exchanges satisfy the braid, flip and square identities.

## Main definitions

* `RibbonData.opsData`: the chord operations.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X]

namespace RibbonData

variable (K : RibbonData X)

/-- The joining depends on the relative position only. -/
theorem mergeMap_congr {i i' : ℕ} {a b a' b' : Chord} (hab : IsPair a b) (hab' : IsPair a' b')
    (h₁ : a.1 = i ↔ a'.1 = i') (h₂ : b.1 = i + 1 ↔ b'.1 = i' + 1) (h : SameConfig a b a' b') :
    K.mergeMap i a b = K.mergeMap i' a' b' := by
  obtain ⟨-, -, d₁, -, -, d₄⟩ := hab
  obtain ⟨-, -, d₁', -, -, d₄'⟩ := hab'
  obtain ⟨s₁, s₂, s₃, s₄⟩ := h
  have e₁ : a.1 < b.1 ↔ a'.1 < b'.1 := by omega
  have e₂ : a.2 < b.2 ↔ a'.2 < b'.2 := by omega
  simp only [mergeMap, h₁, h₂, e₁, e₂]

/-- The chord operations of ribbon data. -/
def opsData : OpsData X where
  exch := K.exch
  flipMap := K.flipMap
  exch_congr := K.exch_congr
  exch_exch := K.exch_exch
  exch_braid _ _ h := K.exch_braid h
  flipMap_not := K.flipMap_not
  flipMap_exch := K.flipMap_exch
  flipMap_braid := K.flipMap_braid
  exch_square := K.exch_square
  unit := η[X]
  integral := K.Lam
  close := K.lam
  merge := K.mergeMap
  comul := Δ[X] ≫ (β_ X X).inv
  counit := ε[X]
  merge_congr h h' _ _ _ _ := K.mergeMap_congr h h'
  unit_exch := K.exch_unit
  integral_exch := K.exch_Lam
  close_exch := K.exch_lam
  merge_exch := K.exch_merge
  comul_exch _ := K.exch_comul
  counit_exch _ := K.exch_counit

end RibbonData

end HandleCalculus.FreeBP
