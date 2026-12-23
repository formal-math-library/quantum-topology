/-
Izumi's formulas for the group of order three.
-/
import Canon.Lemmas.Cuntz.Izumi
import Canon.Lemmas.Links2.Izumi.OrderThree

/-!
# Izumi's formulas for the group of order three

The proofs write the images of the generators `s` and `t g` of the Cuntz algebra under Izumi's
endomorphism `ρ` and under the automorphisms `α g` for the group of order three only.  They are the
official images, which are defined for every finite abelian group and every family of structure
constants.

## Main results

* `Published2.Links.IzumiFormulas.alphaFam_eq`: the automorphisms.
* `Published2.Links.IzumiFormulas.izumiA_eq`: the structure constants.
* `Published2.Links.IzumiFormulas.rhoFam_eq`: the endomorphism.
-/

namespace Published2.Links.IzumiFormulas

open _root_.Haagerup

/-- **The images under the automorphisms.** -/
theorem alphaFam_eq {B : Type*} (g : ZMod 3) (v : Letter → B) :
    alphaFam g v = Izumi.alphaFamily g v := by
  funext i
  rcases i with _ | h
  · rfl
  · exact congrArg (fun k => v (some k)) (by revert g h; decide)

/-- The dimensions agree. -/
theorem d_eq : d = Izumi.dim (ZMod 3) := Published2.Haagerup.dim_eq.symm

/-- **The structure constants.** -/
theorem izumiA_eq (h k : ZMod 3) : izumiA h k = Published2.Haagerup.structureConstant h k := by
  have hd : d ^ 2 = 3 * d + 1 := by
    have := Izumi.dim_sq (ZMod 3)
    rwa [← d_eq, ZMod.card] at this
  have h1 : 1 < d := by
    have := Real.sqrt_nonneg 13
    rw [d]
    linarith
  have hs : √(4 * d - 1) = (d - 1) * √(d - 1) := by
    rw [show 4 * d - 1 = (d - 1) ^ 2 * (d - 1) by linear_combination -d * hd,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hc : (d - 1 : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h1).ne'
  rw [izumiA, Published2.Haagerup.structureConstant, ← d_eq, hs]
  push_cast
  have h3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rcases h3 h with rfl | rfl | rfl <;> rcases h3 k with rfl | rfl | rfl <;>
    simp [h10, h20, h12, h10.symm, h20.symm, h12.symm]
  all_goals field_simp
  ring

/-- **The images under the endomorphism.** -/
theorem rhoFam_eq {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] (v : Letter → B) :
    rhoFam v = Izumi.rhoFamily Published2.Haagerup.structureConstant v := by
  funext i
  rcases i with _ | g
  · simp only [rhoFam, Izumi.rhoFamily, d_eq, Complex.ofReal_inv]
  · simp only [rhoFam, Izumi.rhoFamily, d_eq, Complex.ofReal_inv, izumiA_eq]
    congr 1
    refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun h =>
      Fintype.sum_equiv (Equiv.subRight g) _ _ fun k => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [show g + (h - g) + (k - g) = h + k - g by abel]

end Published2.Links.IzumiFormulas
