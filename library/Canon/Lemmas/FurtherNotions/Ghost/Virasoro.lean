/-
The Virasoro relations of the ghosts, with central charge `-2`.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Modes

/-!
# The Virasoro relations of the ghosts

The commutator of a Virasoro operator with a normally ordered pair of modes is a combination of two
such pairs, and a number when the order changes.  Summed over the pairs, the numbers give the
central charge `-2`.

## Main results

* `FurtherNotions.Ghost.virasoro_mul_virasoro_sub`: the relations at one point.
* `FurtherNotions.Ghost.virasoro_mul_virasoro_of_ne`: operators at two points commute.
-/

noncomputable section

open FreeFermion

namespace FurtherNotions.Ghost

variable {ι : Type*} [DecidableEq ι]

/-- The number by which the normal order of a pair with the mode `bₐ` changes when `a` moves
to `m + a`. -/
def orderChange (m a : ℤ) : ℂ :=
  if a < 0 ∧ 0 ≤ m + a then -a else if 0 ≤ a ∧ m + a < 0 then a else 0

/-- **The commutator of a Virasoro operator and a normally ordered pair.** -/
theorem virasoro_mul_orderedPair_sub (i : ι) (m a k : ℤ) :
    virasoro i m * orderedPair i a k - orderedPair i a k * virasoro i m =
      -((a : ℂ) • orderedPair i (m + a) k) - ((m : ℂ) + k) • orderedPair i a (m + k) +
        (if m + a + k = 0 then orderChange m a else 0) • 1 := by
  have hb := virasoro_mul_bMode_sub i i m a
  have hc := virasoro_mul_cMode_sub i i m k
  have h := bMode_mul_cMode_add i i (m + a) k
  simp only [if_true, true_and] at hb hc h
  have h' : (if m + a + k = 0 then (1 : Module.End ℂ (Fock ι)) else 0) =
      (if m + a + k = 0 then (1 : ℂ) else 0) • 1 := by split_ifs <;> simp
  rw [h'] at h
  have e₁ := congrArg (· * cMode i k) hb
  have e₂ := congrArg (bMode i a * ·) hc
  have e₃ := congrArg (cMode i k * ·) hb
  have e₄ := congrArg (· * bMode i a) hc
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc] at e₁ e₂ e₃ e₄
  have key : ∀ z : ℂ, (if m + a + k = 0 then z else 0) =
      z * if m + a + k = 0 then 1 else 0 := fun z => by split_ifs <;> simp
  rw [key, orderChange]
  by_cases ha : a < 0 <;> by_cases hm : m + a < 0
  · rw [orderedPair, orderedPair, orderedPair, if_pos ha, if_pos hm, if_pos ha,
      if_neg (by omega), if_neg (by omega), mul_assoc]
    linear_combination (norm := module) e₁ + e₂
  · rw [orderedPair, orderedPair, orderedPair, if_pos ha, if_neg hm, if_pos ha,
      if_pos (by omega), mul_assoc]
    linear_combination (norm := module) e₁ + e₂ - (a : ℂ) • h
  · rw [orderedPair, orderedPair, orderedPair, if_neg ha, if_pos hm, if_neg ha,
      if_neg (by omega), if_pos (by omega), neg_mul, mul_neg, mul_assoc]
    linear_combination (norm := module) -e₃ - e₄ + (a : ℂ) • h
  · rw [orderedPair, orderedPair, orderedPair, if_neg ha, if_neg hm, if_neg ha,
      if_neg (by omega), if_neg (by omega), neg_mul, mul_neg, mul_assoc]
    linear_combination (norm := module) -e₃ - e₄

/-- A sum of products of two numbers with a fixed sum. -/
theorem sum_mul_sub (M : ℕ) (x : ℂ) :
    ∑ r ∈ Finset.range M, (r : ℂ) * (x - r) =
      x * (M * (M - 1)) / 2 - M * (M - 1) * (2 * M - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The central term**: the sum of the changes of the normal order. -/
theorem finsum_orderChange (m : ℤ) :
    ∑ᶠ k : ℤ, (k : ℂ) * orderChange m (-m - k) = -((m : ℂ) ^ 3 - m) / 6 := by
  obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [finsum_eq_sum_of_support_subset (s := (Finset.range M).image fun r : ℕ => -(r : ℤ)) _
      fun k hk => ?_, Finset.sum_image fun r _ r' _ h => by simpa using h]
    · have h := sum_mul_sub M M
      rw [← neg_inj, ← Finset.sum_neg_distrib]
      refine (Finset.sum_congr rfl fun r hr => ?_).trans (h.trans (by push_cast; ring))
      have hr := Finset.mem_range.1 hr
      rw [orderChange, if_pos (by omega)]
      push_cast
      ring
    · by_contra hmem
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
        not_and] at hmem
      refine hk ?_
      dsimp only
      rw [orderChange, if_neg fun h => hmem (-k).toNat (by omega) (by omega), if_neg (by omega),
        mul_zero]
  · rw [finsum_eq_sum_of_support_subset (s := (Finset.range (M + 1)).image fun r : ℕ => (r : ℤ)) _
      fun k hk => ?_, Finset.sum_image fun r _ r' _ h => by simpa using h]
    · have h := sum_mul_sub (M + 1) M
      refine (Finset.sum_congr rfl fun r hr => ?_).trans (h.trans (by push_cast; ring))
      have hr := Finset.mem_range.1 hr
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simp
      · rw [orderChange, if_neg (by omega), if_pos (by omega)]
        push_cast
        ring
    · by_contra hmem
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
        not_and] at hmem
      refine hk ?_
      dsimp only
      rw [orderChange, if_neg (by omega), if_neg fun h => hmem k.toNat (by omega) (by omega),
        mul_zero]

/-- Only finitely many pairs change their order. -/
theorem finite_support_orderChange (m n : ℤ) :
    (Function.support fun k : ℤ => (k : ℂ) * orderChange m (n - k)).Finite := by
  refine (Set.finite_Icc (n - |m|) (n + |m|)).subset fun k hk => ?_
  by_contra h
  refine hk ?_
  rw [Set.mem_Icc] at h
  have := neg_abs_le m
  have := le_abs_self m
  dsimp only
  rw [orderChange, if_neg (by omega), if_neg (by omega), mul_zero]

/-- **The Virasoro relations** of the operators at one point, with central charge `-2`. -/
theorem virasoro_mul_virasoro_sub (i : ι) (m n : ℤ) :
    virasoro i m * virasoro i n - virasoro i n * virasoro i m =
      ((m : ℂ) - n) • virasoro i (m + n) +
        (if m + n = 0 then -2 / 12 * ((m : ℂ) ^ 3 - m) else 0) • 1 := by
  refine LinearMap.ext fun v => ?_
  have hs := finite_support_orderedPair i (m + n) v
  set A : ℤ → Fock ι := fun k => (k : ℂ) • orderedPair i (m + n - k) k v with hA
  have hsmul : ∀ g : ℤ → ℂ, (Function.support fun k => g k • A k).Finite := fun g =>
    hs.subset fun k hk h => hk (by simp only [h, smul_zero])
  have hterm : ∀ k : ℤ, (k : ℂ) • (orderedPair i (n - k) k * virasoro i m -
      virasoro i m * orderedPair i (n - k) k) v =
        ((n : ℂ) - k) • A k + (((m + k : ℤ) : ℂ) - m) • A (m + k) -
          ((k : ℂ) * if m + n = 0 then orderChange m (n - k) else 0) • v := fun k => by
    rw [← neg_sub (virasoro i m * _), virasoro_mul_orderedPair_sub,
      show m + (n - k) + k = m + n by ring, show m + (n - k) = m + n - k by ring, hA]
    dsimp only
    rw [show m + n - (m + k) = n - k by ring]
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    push_cast
    module
  have hnumber : (∑ᶠ k : ℤ, ((k : ℂ) * if m + n = 0 then orderChange m (n - k) else 0) • v) =
      (if m + n = 0 then -((m : ℂ) ^ 3 - m) / 6 else 0) • v := by
    rw [← finsum_smul]
    congr 1
    split_ifs with h
    · rw [← finsum_orderChange, show n = -m by omega]
    · simp
  have hfin : (Function.support fun k : ℤ =>
      ((k : ℂ) * if m + n = 0 then orderChange m (n - k) else 0) • v).Finite :=
    (finite_support_orderChange m n).subset fun k hk h => hk (by
      dsimp only at h ⊢
      split_ifs
      · rw [h, zero_smul]
      · rw [mul_zero, zero_smul])
  have hfin' : (Function.support fun k : ℤ => (((m + k : ℤ) : ℂ) - m) • A (m + k)).Finite :=
    (hsmul fun k => (k : ℂ) - m).preimage (Equiv.addLeft m).injective.injOn
  have hshift : (∑ᶠ k : ℤ, (((m + k : ℤ) : ℂ) - m) • A (m + k)) = ∑ᶠ k : ℤ, ((k : ℂ) - m) • A k :=
    finsum_comp_equiv (Equiv.addLeft m) (f := fun k : ℤ => ((k : ℂ) - m) • A k)
  have hsum : (∑ᶠ k : ℤ, (((n : ℂ) - k) • A k + ((k : ℂ) - m) • A k)) =
      ((n : ℂ) - m) • virasoro i (m + n) v := by
    change _ = ((n : ℂ) - m) • ∑ᶠ k, A k
    rw [smul_finsum]
    exact finsum_congr fun k => by module
  have h := virasoro_commutator_apply i n (virasoro i m) v
  rw [finsum_congr hterm, finsum_sub_distrib ((hsmul _).union hfin' |>.subset
    (Function.support_add _ _)) hfin, finsum_add_distrib (hsmul _) hfin', hnumber, hshift,
    ← finsum_add_distrib (hsmul _) (hsmul _), hsum] at h
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply]
  rw [← neg_sub, h]
  split_ifs <;> module

/-- **Virasoro operators at two points commute.** -/
theorem virasoro_mul_virasoro_of_ne {i j : ι} (h : i ≠ j) (m n : ℤ) :
    virasoro i m * virasoro j n = virasoro j n * virasoro i m := by
  refine LinearMap.ext fun v => sub_eq_zero.1 ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, virasoro_commutator_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have hb : Commute (virasoro j n) (bMode i (m - k)) := sub_eq_zero.1 <| by
    rw [virasoro_mul_bMode_sub, if_neg h.symm, zero_smul]
  have hc : Commute (virasoro j n) (cMode i k) := sub_eq_zero.1 <| by
    rw [virasoro_mul_cMode_sub, if_neg h.symm, zero_smul]
  have hbc : Commute (virasoro j n) (orderedPair i (m - k) k) := by
    rw [orderedPair]
    split_ifs
    · exact hb.mul_right hc
    · exact (hc.mul_right hb).neg_right
  rw [hbc.eq, sub_self, LinearMap.zero_apply, smul_zero]

end FurtherNotions.Ghost
