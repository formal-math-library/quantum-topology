/-
The signs of changes of limits at the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees

/-!
# Signs of changes of limits

The sign of a change of a limit at an end of a manifold is `1` or `-1`, and it depends only on the
degrees of the limits.

## Main results

* `FurtherProofs.InstantonKnot.endSign_mul_self`
* `FurtherProofs.InstantonKnot.endSign_congr`
-/

namespace FurtherProofs.InstantonKnot

variable {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] {ε : κ → ℝ} {r : κ → R}
  {d : ∀ k, 𝓛 k → ZMod 2} {a : (∀ k, 𝓛 k) → ZMod 2}

theorem endSign_mul_self (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    endSign ε r d a x k t * endSign ε r d a x k t = 1 := by
  have h1 := neg_one_pow_mul_self ((d k (x k) + d k t) * a x).val
  have h2 := neg_one_pow_mul_self
    ((d k (x k) + d k t) * ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j)).val
  unfold endSign
  split_ifs
  · rw [mul_mul_mul_comm, h1, h2, one_mul]
  · rw [one_mul, h2]

/-- The sign depends only on degrees. -/
theorem endSign_congr {x y : ∀ k, 𝓛 k} {k : κ} {s t : 𝓛 k} (h : ∀ j, d j (x j) = d j (y j))
    (ha : a x = a y) (ht : d k s = d k t) : endSign ε r d a x k s = endSign ε r d a y k t := by
  simp only [endSign, h, ha, ht]

end FurtherProofs.InstantonKnot
