/-
Non-zero classes with coefficients in the units of a field, for groups of order two and four.
-/
import Canon.Lemmas.GroupCohomology.TrivialUnitsThree
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Obstruction
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Sign classes of degrees three and four

Let `s` be the sign character of `ℤ/2`.

* `TensorCat.exists_class_three_ne_zero`: `(g, h, l) ↦ s (g h l)`, normalised, has a non-zero
  class in `H³(ℤ/2, ℂ^×)`.
* `TensorCat.exists_class_four_ne_zero`: for the two projections `p`, `q` of the Klein group the
  class of `(g, h, l, n) ↦ s (p g * q h * q l * q n)` in degree four is not zero: the product of
  its values along a cycle is `-1`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory groupCohomology trivialUnitsModule

/-- The sign of an element of `ℤ/2`. -/
def zmodTwoSign (a : ZMod 2) : ℂˣ :=
  if a = 0 then 1 else -1

theorem zmodTwoSign_add (a b : ZMod 2) : zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [zmodTwoSign]; decide

theorem zmodTwoSign_one : zmodTwoSign 1 = -1 := if_neg (by decide)

/-- The group with two elements. -/
abbrev SignGroup : Type := Multiplicative (ZMod 2)

/-- A non-zero class of degree three. -/
theorem exists_class_three_ne_zero :
    ∃ x : groupCohomology (trivialUnitsModule.{0, 0} ℂ SignGroup) 3, x ≠ 0 := by
  let ω : SignGroup → SignGroup → SignGroup → ℂˣ := fun g h l =>
    zmodTwoSign (g.toAdd * h.toAdd * l.toAdd)
  have hω : IsMulCocycle₃B ω := fun a b c d => by
    simp only [ω, ← zmodTwoSign_add, toAdd_mul]
    congr 1
    generalize a.toAdd = a, b.toAdd = b, c.toAdd = c, d.toAdd = d
    revert a b c d
    decide
  obtain ⟨z, hz⟩ := exists_cocycleValue_eq hω
  refine ⟨π (trivialUnitsModule.{0, 0} ℂ SignGroup) 3 z, fun h0 => ?_⟩
  obtain ⟨ψ, hψ⟩ := (π_eq_iff 0 z).1 ((map_zero _).trans h0.symm)
  let e : SignGroup := 1
  let g : SignGroup := Multiplicative.ofAdd 1
  have h₁ := hψ g g g
  have h₂ := hψ g e g
  rw [cocycleValue_zero, hz, one_mul] at h₁ h₂
  have hg : g * g = e := by decide
  have v₁ : ω g g g = -1 := zmodTwoSign_one ▸ congrArg zmodTwoSign (by decide)
  have v₂ : ω g e g = 1 := if_pos (by decide)
  rw [v₁, hg] at h₁
  rw [v₂, mul_one g, one_mul g] at h₂
  refine absurd (congrArg Units.val (show (-1 : ℂˣ) = 1 from ?_)) (by norm_num)
  calc (-1 : ℂˣ) = ψ g g * ψ e g * (ψ g g * ψ g e)⁻¹ * 1 := by rw [mul_one]; exact h₁
    _ = ψ g g * ψ e g * (ψ g g * ψ g e)⁻¹ *
        (ψ g e * ψ g g * (ψ e g * ψ g g)⁻¹) := by rw [← h₂]
    _ = 1 := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel

/-- The group with four elements, none of order four. -/
abbrev KleinGroup : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- A non-zero class of degree four. -/
theorem exists_class_four_ne_zero :
    ∃ x : groupCohomology (trivialUnitsModule.{0, 0} ℂ KleinGroup) 4, x ≠ 0 := by
  let f : KleinGroup → KleinGroup → KleinGroup → KleinGroup → ℂˣ := fun g h l n =>
    zmodTwoSign (g.toAdd.1 * h.toAdd.2 * l.toAdd.2 * n.toAdd.2)
  have hf : ∀ a b c d e : KleinGroup,
      f b c d e / f (a * b) c d e * f a (b * c) d e / f a b (c * d) e * f a b c (d * e) /
        f a b c d = 1 := fun a b c d e => by
    have hd : ∀ x y : ZMod 2, zmodTwoSign x / zmodTwoSign y = zmodTwoSign (x - y) := fun x y => by
      rw [div_eq_iff_eq_mul, ← zmodTwoSign_add, sub_add_cancel]
    simp only [f, hd, ← zmodTwoSign_add]
    refine (congrArg zmodTwoSign ?_).trans (if_pos rfl)
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    ring
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{0, 0} ℂ KleinGroup) 4
      (trivialUnitsCochain₄ f) = 0 := funext fun v => by
    rw [d_trivialUnitsCochain₄, hf]
    rfl
  let z := cocyclesMk (trivialUnitsCochain₄ f) hd
  have hz : unitsOfCocycle₄ z = f := funext fun g => funext fun h => funext fun l =>
    funext fun n => by
      rw [unitsOfCocycle₄, iCocycles_mk]
      rfl
  refine ⟨π (trivialUnitsModule.{0, 0} ℂ KleinGroup) 4 z, fun h0 => ?_⟩
  obtain ⟨γ, hγ⟩ := (π_eq_zero_iff_exists_units z).1 h0
  rw [hz] at hγ
  let o : KleinGroup := 1
  let a : KleinGroup := Multiplicative.ofAdd (1, 0)
  let b : KleinGroup := Multiplicative.ofAdd (0, 1)
  let ab : KleinGroup := Multiplicative.ofAdd (1, 1)
  have e₁ : b * b = o := by decide
  have e₂ : a * b = ab := by decide
  have e₃ : b * a = ab := by decide
  have e₄ : o * a = a := by decide
  have e₅ : a * o = a := by decide
  have e₆ : o * b = b := by decide
  have e₇ : b * o = b := by decide
  have key : ∀ g h l n : KleinGroup, Additive.ofMul (f g h l n) =
      Additive.ofMul (γ h l n * γ g (h * l) n * γ g h l) -
        Additive.ofMul (γ g h (l * n) * γ (g * h) l n) := fun g h l n => by
    rw [← hγ, ofMul_mul (f g h l n), add_sub_cancel_right]
  have v : ∀ g h l n : KleinGroup, g.toAdd.1 * h.toAdd.2 * l.toAdd.2 * n.toAdd.2 = 0 →
      Additive.ofMul (f g h l n) = 0 := fun g h l n e => by
    simp only [f, e]
    exact congrArg Additive.ofMul (if_pos rfl)
  have sum : Additive.ofMul (f a b b b) - Additive.ofMul (f b a b b) +
      Additive.ofMul (f b b a b) - Additive.ofMul (f b b b a) +
      (Additive.ofMul (f a b o b) - Additive.ofMul (f b a o b) +
      Additive.ofMul (f b o a b) - Additive.ofMul (f b o b a)) = 0 := by
    simp only [key, e₁, e₂, e₃, e₄, e₅, e₆, e₇, ofMul_mul]
    abel
  rw [v b a b b (by decide), v b b a b (by decide), v b b b a (by decide),
    v a b o b (by decide), v b a o b (by decide), v b o a b (by decide),
    v b o b a (by decide)] at sum
  simp only [add_zero, sub_zero] at sum
  have hs : f a b b b = -1 := zmodTwoSign_one ▸ congrArg zmodTwoSign (by decide)
  rw [hs] at sum
  exact absurd (congrArg Units.val (Additive.ofMul.injective sum : (-1 : ℂˣ) = 1)) (by norm_num)

end TensorCat

end
