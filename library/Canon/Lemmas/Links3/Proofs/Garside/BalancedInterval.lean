import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Published3.Garside.BalancedInterval

/-!
# Balanced intervals

A balanced interval of the proofs consists of a length with natural values on a group and an element
`Δ`, so that the interval `[1, Δ]` is balanced.

## Main results

* `Published3.Links.GarsideInterval.equiv`: the balanced intervals of the proofs are the official
  ones for lengths that satisfy the triangle inequality and vanish at the identity alone.
-/

namespace Published3.Links.GarsideInterval

/-- **Balanced intervals** of a group: those of the proofs are the official ones for lengths with
natural values that satisfy the triangle inequality and vanish at the identity alone. -/
def equiv (W : Type*) [Group W] : GarsideBaxter.BalancedInterval W ≃
    {I : (W → ℕ) × W // I.1 1 = 0 ∧ (∀ x, I.1 x = 0 → x = 1) ∧
      (∀ x y, I.1 (x * y) ≤ I.1 x + I.1 y) ∧ IsBalancedInterval I.1 I.2} where
  toFun I := ⟨(I.len, I.delta), I.len_one, fun _ => I.eq_one, I.mul_le, I.balanced⟩
  invFun I := ⟨I.1.1, I.1.2, I.2.1, I.2.2.1 _, I.2.2.2.1, I.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.GarsideInterval
