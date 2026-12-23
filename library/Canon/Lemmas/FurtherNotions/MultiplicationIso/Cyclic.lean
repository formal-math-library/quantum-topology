/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Finite
import Mathlib.Topology.Instances.ZMod

/-!
# The levels of a cyclic group

The lines of the level `k` of the cyclic group of order `n` are the characters
`g ↦ exp (2 π i k g / n)` over the pairs of residues whose sum has a carry, and trivial over the
other pairs. They can be removed exactly if `n` divides `k`.

## Main definitions

* `FurtherNotions.MultiplicationIso.cyclicLines`: these lines.

## Main results

* `FurtherNotions.MultiplicationIso.exists_cyclic`: the isomorphisms over the multiplication.
-/

open KTheory Multiplicative

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable (n : ℕ) [NeZero n]

/-- The lines of the level `k` of a cyclic group. -/
def cyclicLines (k : ℤ) (x y g : Multiplicative (ZMod n)) : UnitAddCircle :=
  ZMod.toAddCircle ((k : ZMod n) * (((x.toAdd.val + y.toAdd.val) / n : ℕ) : ZMod n) * g.toAdd)

/-- **The levels of a cyclic group.** -/
theorem exists_cyclic (k : ℤ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Type) (_ : TopologicalSpace P)
      (_ : MulAction (Multiplicative (ZMod n)) P)
      (τ : CompactOperatorBundle (Multiplicative (ZMod n))
        (Conjugation (Multiplicative (ZMod n))) H P)
      (μ : MultiplicationIso τ), HasLines μ (cyclicLines n k) ∧
        (HasLines μ 0 ↔ (n : ℤ) ∣ k) := by
  obtain ⟨H, _, _, _, _, P, _, _, τ, μ, hμ⟩ := exists_hasLines (G := Multiplicative (ZMod n))
    (k := cyclicLines n k) fun x y g h => by
      rw [cyclicLines, toAdd_mul, mul_add, map_add]
      rfl
  refine ⟨H, _, _, ‹_›, ‹_›, P, _, _, τ, μ, hμ, fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, hck⟩ := (hμ.iff 0).1 h
    -- add up the lines over the pairs of all residues and one
    let f (j : ZMod n) : UnitAddCircle := c (ofAdd j) (ofAdd 1)
    have h₁ : n • f 1 = 0 := by
      have h (m : ℕ) : c (ofAdd 1) (ofAdd (m : ZMod n)) = m • f 1 := by
        induction m with
        | zero =>
          have h := hc (ofAdd 1) 1 1
          rw [one_mul, left_eq_add] at h
          rw [Nat.cast_zero, zero_smul]
          exact h
        | succ m ih => rw [Nat.cast_succ, ofAdd_add, hc, ih, succ_nsmul]
      rw [← h, ZMod.natCast_self, ← Nat.cast_zero, h, zero_smul]
    have h₂ (j : ZMod n) : f j + f 1 = ZMod.toAddCircle
        ((k : ZMod n) * (((j.val + (1 : ZMod n).val) / n : ℕ) : ZMod n)) + f (j + 1) := by
      have h := hck (ofAdd j) (ofAdd 1) (ofAdd 1)
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add, cyclicLines, toAdd_ofAdd,
        toAdd_ofAdd, mul_one] at h
      exact h
    have h₃ : ∑ j, f (j + 1) = ∑ j, f j := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
    have h₄ := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (ZMod n))) => h₂ j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, h₁, add_zero, h₃, right_eq_add, ← map_sum, ZMod.toAddCircle_eq_zero,
      ← Finset.mul_sum] at h₄
    rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)).eq_or_lt with rfl | hn
    · exact one_dvd k
    have : Fact (1 < n) := ⟨hn⟩
    have hv : (-1 : ZMod n).val + 1 = n := by
      rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one, Nat.sub_add_cancel hn.le]
    rw [Finset.sum_eq_single (-1 : ZMod n) (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ _) h), ZMod.val_one, hv, Nat.div_self (by omega),
      Nat.cast_one, mul_one] at h₄
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd k n).1 h₄
    · have hj' : j.val ≠ (-1 : ZMod n).val := fun h => hj (ZMod.val_injective n h)
      rw [ZMod.val_one, Nat.div_eq_of_lt (by have := j.val_lt; omega), Nat.cast_zero]
  · have h₀ : cyclicLines n k = 0 := by
      funext x y g
      rw [cyclicLines, (ZMod.intCast_zmod_eq_zero_iff_dvd k n).2 h, zero_mul, zero_mul, map_zero]
      rfl
    rwa [h₀] at hμ

end FurtherNotions.MultiplicationIso
