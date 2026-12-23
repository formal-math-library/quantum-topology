/-
The length of the weights of an integrable representation.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Lowered
import Mathlib.Tactic.LinearCombination

/-!
# The length of the weights

For Chevalley generators with a symmetrizable matrix and a highest vector `v` on whose
representation the lowering generators act nilpotently, no weight of a vector lowered from `v` is
longer than the highest weight: a reflection of a weight which is not dominant comes nearer to the
highest weight, and for dominant ones the difference of the square lengths is visibly positive.

## Main results

* `LieAlgebra.contentNorm_nonneg`
-/

noncomputable section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {I : Type*} [Fintype I]

/-- The square length of the highest weight less that of the weight of content `c`, where `ε o` is
half the square length of the simple root `o`. -/
def contentNorm (A : I → I → ℤ) (ε : I → ℚ) (a c : I → ℤ) : ℚ :=
  ∑ o, ε o * c o * (2 * a o - ∑ p, A o p * c p)

/-- Reflections preserve the length. -/
theorem contentNorm_reflect {A : I → I → ℤ} {ε : I → ℚ} (hA : ∀ o, A o o = 2)
    (hε : ∀ o p, ε o * A o p = ε p * A p o) {a c c' : I → ℤ} {o : I}
    (hne : ∀ i, i ≠ o → c' i = c i) (ho : c' o = c o + (a o - ∑ q, A o q * c q)) :
    contentNorm A ε a c' = contentNorm A ε a c := by
  classical
  set p := a o - ∑ q, A o q * c q with hp
  have hc' : ∀ i, c' i = c i + if i = o then p else 0 := fun i => by
    split_ifs with h
    · rw [h, ho]
    · rw [hne i h, add_zero]
  have h1 : ∀ i, ∑ j, A i j * c' j = ∑ j, A i j * c j + A i o * p := fun i => by
    simp [hc', mul_add, sum_add_distrib]
  have h2 : ∑ i, ε i * c i * A i o = ε o * ∑ j, A o j * c j := by
    rw [Int.cast_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_right_comm, ← hε, Int.cast_mul, mul_assoc]
  have h3 : (p : ℚ) = a o - ∑ q, A o q * c q := by rw [hp]; push_cast; rfl
  have h4 : ∀ i, ε i * c' i * (2 * a i - ((∑ j, A i j * c' j : ℤ) : ℚ)) =
      ε i * c i * (2 * a i - ∑ j, A i j * c j) - p * (ε i * c i * A i o) +
        if i = o then ε o * p * (2 * a o - ∑ j, A o j * c j - 2 * p) else 0 := fun i => by
    rw [h1, hc']
    push_cast
    split_ifs with h
    · subst h
      rw [hA]
      push_cast
      ring
    · ring
  have h5 : contentNorm A ε a c' =
      ∑ i, ε i * c' i * (2 * a i - ((∑ j, A i j * c' j : ℤ) : ℚ)) := by
    simp [contentNorm]
  rw [h5, sum_congr rfl fun i _ => h4 i, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2,
    sum_ite_eq' univ o, if_pos (mem_univ o), contentNorm]
  linear_combination -(2 * ε o * p) * h3

variable {k L V : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [AddCommGroup V]
  [Module k V] {ρ : L →ₗ⁅k⁆ Module.End k V} [DecidableEq I] {A : I → I → ℤ} {e f : I → L} {v : V}

/-- **The weights of an integrable representation are not longer than the highest weight.** -/
theorem contentNorm_nonneg (hef : IsChevalley k A e f) {ε : I → ℚ} (hε0 : ∀ o, 0 ≤ ε o)
    (hε : ∀ o p, ε o * A o p = ε p * A p o) (hv : ∀ o, ρ (e o) v = 0) {a : I → ℕ}
    (ha : ∀ o, ρ ⁅e o, f o⁆ v = (a o : k) • v) (hnil : ∀ o w, ∃ n, (ρ (f o) ^ n) w = 0)
    {c : I → ℕ} (hc : loweredSpace ρ f v c ≠ ⊥) :
    0 ≤ contentNorm A ε (fun o => a o) fun o => c o := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ o, c o = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hb : ∀ o, 0 ≤ (a o : ℤ) - ∑ p, A o p * c p
    · refine sum_nonneg fun o _ => mul_nonneg (mul_nonneg (hε0 o) (by positivity)) ?_
      have h1 : 0 ≤ 2 * (a o : ℤ) - ∑ p, A o p * c p := by
        have := hb o
        omega
      exact_mod_cast h1
    · push Not at hb
      obtain ⟨o, ho⟩ := hb
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 ho.le)
      obtain ⟨c', rfl, hc'⟩ := exists_loweredSpace_reflect hef hv ha hc o (hnil o) (p := p) <| by
        have : (a o : ℤ) - ∑ p, A o p * c p = -p := by omega
        rw [contentWeight]
        exact_mod_cast this
      have h1 : ∑ i, (c' + Pi.single o p : I → ℕ) i = ∑ i, c' i + p := by simp [sum_add_distrib]
      have h2 := ih (∑ i, c' i) (by omega) hc' rfl
      rwa [contentNorm_reflect hef.diag hε (c := fun i => c' i) (o := o)]
      · intro i hi
        simp [hi]
      · simp [mul_add, sum_add_distrib, Pi.single_apply, hef.diag] at hp ⊢
        omega

end LieAlgebra

end
