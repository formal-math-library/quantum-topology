/-
The contribution of a disc from the weights of its deformations and obstructions.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Disc
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The contribution of a disc, from weights

The circle acts on the deformations of an invariant disc with the weights `1, …, min p q` and on
its obstructions with the weights strictly between `max p q` and `p + q`, each once.  The quotient
of the Euler classes is then a quotient of factorials, divided by the unit of the weights.

## Main results

* `FurtherNotions.TorusKnotBrane.movingEuler_div_movingEuler`: the quotient of the Euler classes.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open GromovWitten.TorusKnotBrane

variable {K : Type*} [Field K] [CharZero K]

/-- The product of the weights `a < k ≤ b`. -/
theorem prod_Ico_succ_mul (w : K) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Ico a b, ((k + 1 : K) * w) = w ^ (b - a) * (b.factorial / a.factorial) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Nat.factorial_ne_zero]
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih, Nat.succ_sub hab, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The Euler class of the moving part of a representation of the circle in which the weights
`a < k ≤ b` occur once and no others occur. -/
theorem movingEuler_eq {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ Circle V) {a b : ℕ} (hab : a ≤ b) (w : K)
    (h : ∀ k : ℕ, 0 < k →
      Module.finrank ℝ (weightPart ρ k) = if a < k ∧ k ≤ b then 2 else 0) :
    movingEuler ρ w = w ^ (b - a) * (b.factorial / a.factorial) := by
  have h1 (k : ℕ) : ((k + 1 : K) * w) ^ (Module.finrank ℝ (weightPart ρ (k + 1)) / 2) =
      if k ∈ Finset.Ico a b then (k + 1) * w else 1 := by
    rw [h _ k.succ_pos]
    simp only [Finset.mem_Ico, Nat.lt_succ_iff, Nat.succ_le_iff]
    split_ifs <;> simp
  have h2 : Function.mulSupport (fun k : ℕ => if k ∈ Finset.Ico a b then (k + 1 : K) * w else 1) ⊆
      Finset.Ico a b := fun k hk => by_contra fun h2 => hk (if_neg h2)
  rw [movingEuler, finprod_congr h1, finprod_eq_prod_of_mulSupport_subset _ h2,
    Finset.prod_congr rfl fun k hk => if_pos hk, prod_Ico_succ_mul w hab]

/-- The quotient of the Euler classes of the obstructions and the deformations of a disc, from the
weights of the circle on them; the weight `1` is `w`. -/
theorem movingEuler_div_movingEuler {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W]
    [Module ℝ W] (ρ : Representation ℝ Circle V) (σ : Representation ℝ Circle W) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (w : K)
    (hσ : ∀ k : ℕ, 0 < k →
      Module.finrank ℝ (weightPart σ k) = if k ≤ min p q then 2 else 0)
    (hρ : ∀ k : ℕ, 0 < k →
      Module.finrank ℝ (weightPart ρ k) = if max p q < k ∧ k < p + q then 2 else 0) :
    movingEuler ρ w / movingEuler σ w =
      (p + q - 1).factorial / (p.factorial * q.factorial) / w := by
  have h1 : max p q ≤ p + q - 1 := by omega
  have h2 : p + q - 1 - max p q + 1 = min p q := by omega
  have h3 : p.factorial * q.factorial = (min p q).factorial * (max p q).factorial := by
    rcases le_total p q with h | h <;> simp [h, mul_comm]
  rw [movingEuler_eq σ (min p q).zero_le _ (fun k hk => by simp [hσ k hk, hk]),
    movingEuler_eq ρ h1 _ (fun k hk => (hρ k hk).trans (if_congr (by omega) rfl rfl)),
    ← Nat.cast_mul, h3, tsub_zero, ← h2, pow_succ]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h5 : ((max p q).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h6 : ((p + q - 1 - max p q + 1).factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [Nat.factorial_zero]
  push_cast
  field_simp

end FurtherNotions.TorusKnotBrane
