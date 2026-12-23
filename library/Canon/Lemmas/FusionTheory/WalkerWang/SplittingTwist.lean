/-
Monodromies of two parallel ends on a channel.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideAdjacent
import Canon.Lemmas.FusionTheory.WalkerWang.BondPair
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk

/-!
# Monodromies on a channel

Two parallel ends collect a monodromy where one of them has to pass the other. On a channel it is
a scalar, and with the twists of the two ends it is the twist of the channel.

## Main results

* `FusionTheory.splitting_comp_monodromy`: the monodromy on a channel.
* `FusionTheory.splitting_comp_linkTwist`: what a link leaves, on a channel.
* `FusionTheory.SplittingVertex.turnPhase_mul_monodromy`: balancing in scalars.
-/

open CategoryTheory MonoidalCategory BraidSlide Matrix

universe u

namespace CategoryTheory.BraidSlide

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- A crossing carries the monodromy of the one order to that of the other. -/
theorem crossing_comp_monodromy (o o₀ : Bool) (S T : C) :
    (crossing o₀ S T).hom ≫ (monodromy o T S).hom =
      (monodromy o S T).hom ≫ (crossing o₀ S T).hom := by
  cases o <;> cases o₀ <;> simp [monodromy, crossing]

/-- The monodromy moved back over a crossing. -/
@[reassoc]
theorem crossing_inv_comp_monodromy (o o₀ : Bool) (S T : C) :
    (crossing o₀ S T).inv ≫ (monodromy o S T).hom =
      (monodromy o T S).hom ≫ (crossing o₀ S T).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq, crossing_comp_monodromy]

end CategoryTheory.BraidSlide

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (B : T.Braiding)

/-- The monodromy of two ends on their channel is a scalar. -/
theorem splitting_comp_monodromy (o : Bool) {t s w : M} (al : T.V t s w) :
    letI := B.braidedCategory
    splitting al ≫ (BraidSlide.monodromy o (simpleObj T t) (simpleObj T s)).hom =
      B.monodromy o t s w • splitting al := by
  let _ := B.braidedCategory
  rw [BraidSlide.monodromy, Iso.trans_hom, B.crossing_hom, B.crossing_hom, ← Category.assoc]
  refine ((congrArg (· ≫ _) (Braiding.splitting_comp_exchange _ al)).trans
    (Preadditive.sum_comp _ _ _)).trans ?_
  refine (Finset.sum_congr rfl fun al' _ => (Linear.smul_comp _ _ _ _ _ _).trans
    (congrArg (_ • ·) (Braiding.splitting_comp_exchange _ al'))).trans ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply]
  have h : B.exchangeMatrix o t s w * B.exchangeMatrix o s t w = B.monodromy o t s w • 1 := by
    conv_lhs => rw [B.exchangeMatrix_eq_monodromy_smul o t s w, Matrix.smul_mul]
    have h' := B.exchangeMatrix_mul_not (!o) t s w
    rw [Bool.not_not] at h'
    rw [h']
  rw [h]
  simp [Matrix.one_apply, ite_smul]

/-- What a link leaves, seen on a channel, where the second end is the left one at both ends of
the link. -/
theorem splitting_comp_linkTwist (o o₀ : Bool) {t s w : M} (al : T.V t s w) (c : Bool) :
    letI := B.braidedCategory
    splitting al ≫ (crossing o₀ (simpleObj T s) (simpleObj T t)).inv ≫
        (linkTwist o (simpleObj T s) (simpleObj T t) true c).hom =
      (bif c then 1 else B.monodromy o t s w) •
        (splitting al ≫ (crossing o₀ (simpleObj T s) (simpleObj T t)).inv) := by
  let _ := B.braidedCategory
  cases c
  · simp only [linkTwist, cond_false]
    rw [crossing_inv_comp_monodromy, ← Category.assoc (splitting al), splitting_comp_monodromy,
      Linear.smul_comp]
  · simp [linkTwist]

namespace SplittingVertex

/-- The twists of two ends times their monodromy on a channel make the twist of the channel. -/
theorem turnPhase_mul_monodromy (o : Bool) (t s w : M) :
    turnPhase B o t * turnPhase B o s * B.monodromy o t s w = turnPhase B o w := by
  have ht := B.topologicalSpin_ne_zero t
  have hs := B.topologicalSpin_ne_zero s
  cases o <;> simp only [turnPhase, Braiding.monodromy, cond_true, cond_false]
  · rw [← star_mul', ← star_mul', mul_div_cancel₀ _ (mul_ne_zero ht hs)]
  · rw [mul_div_cancel₀ _ (mul_ne_zero ht hs)]

end SplittingVertex

end FusionTheory
