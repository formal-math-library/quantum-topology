/-
The remaining terms of Rickard complexes as divided powers.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FoamCategories.Rickard.DividedPowerCongr

/-!
# The remaining terms of Rickard complexes

A product of two divided powers one of whose exponents is `0` is one divided power, and a divided
power of exponent `0` is the empty word.

* `FoamCat.Sl2.blocksObj_eq_dividedPower`, `FoamCat.Sl2.blocksObj_eq_dividedPower'`: the terms
  of degree `0` of `T_i` and of `T_i⁻¹`.
* `FoamCat.Sl2.dividedPower_eq_nil`: a divided power of exponent `0` is the empty word.
-/

open CategoryTheory Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}

/-- A block of exponent `0` has no diagram. -/
theorem blockIdem_zero (lam : Fin (m - 1) → ℤ) (e : ℤˣ)
    (u v : List (KacMoody.Letter (Fin (m - 1)))) :
    (KacMoody.blockIdem ℤ (slRoot m) lam e i 0 u v :
      PreCell ℤ (KacMoody.Letter (Fin (m - 1))) (KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ)
        (LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ)))) = 1 := by
  simp [blockIdem, longCross, stairDots]
  exact one_smul ℤ _

/-- **A product with second exponent `0` is one divided power.** -/
theorem blocksObj_eq_dividedPower (e : ℤˣ) (a : ℕ)
    (hab : (e : ℤ) * slCoroot m i lam = ((0 : ℕ) : ℤ) - a)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, a)] =
      lam - slCoroot m i lam • slRoot m i) :
    (blocksObj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous e i lam a 0 hab 0 :) =
      UdotSl.dividedPower [(e, i, a)] lam _ hw := by
  refine Eq.trans ?_ (KacMoody.U.dividedPower_eq_divPowObj (QuantumGroup.glCartan m) _ _ _
    [(e, i, a)] lam _ hw).symm
  refine U.divPowObj_congr _ _ (by simp [twoBlock, plainWord]) ?_
    (by simp [KacMoody.divShift, twoBlock])
  simp only [seqIdem_twoBlock, blockIdem_zero, mul_one]
  simp [seqIdem, plainWord]

/-- **A product with first exponent `0` is one divided power.** -/
theorem blocksObj_eq_dividedPower' (e : ℤˣ) (b : ℕ)
    (hab : (e : ℤ) * slCoroot m i lam = (b : ℤ) - ((0 : ℕ) : ℤ))
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(-e, i, b)] =
      lam - slCoroot m i lam • slRoot m i) :
    (blocksObj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous e i lam 0 b hab 0 :) =
      UdotSl.dividedPower [(-e, i, b)] lam _ hw := by
  refine Eq.trans ?_ (KacMoody.U.dividedPower_eq_divPowObj (QuantumGroup.glCartan m) _ _ _
    [(-e, i, b)] lam _ hw).symm
  refine U.divPowObj_congr _ _ (by simp [twoBlock, plainWord]) ?_
    (by simp [KacMoody.divShift, twoBlock])
  simp only [seqIdem_twoBlock, blockIdem_zero, one_mul]
  simp [seqIdem, plainWord]

/-- A divided power of exponent `0` is the empty word. -/
theorem dividedPower_eq_nil (e : ℤˣ) {a : ℕ} {mu : Fin (m - 1) → ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, a)] = mu) (ha : a = 0)
    (hp : lam = mu) :
    UdotSl.dividedPower [(e, i, a)] lam mu hw = wordObj lam mu [] hp 0 := by
  subst ha hp
  refine Eq.trans (KacMoody.U.dividedPower_eq_divPowObj (QuantumGroup.glCartan m) _ _ _
    [(e, i, 0)] lam _ hw) ?_
  refine Eq.trans (U.divPowObj_congr (w' := []) hw (by simp [QuantumGroup.Udot.wtDiv])
    (s' := 0) (by simp [plainWord]) ?_ (by simp [KacMoody.divShift])) ?_
  · simp only [seqIdem, blockIdem_zero, mul_one]
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  funext x y
  obtain ⟨⟩ := x
  obtain ⟨⟩ := y
  refine Eq.trans ?_ (Mat_.id_apply_self _ _).symm
  rfl

end FoamCat.Sl2
