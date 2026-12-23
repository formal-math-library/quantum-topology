import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.TderCohomology

/-!
# The term of degree two of `log Φ_F`

For a tangential automorphism `F = exp u` of the free Lie algebra on two generators, the
pentagon solution `Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` is the tangential automorphism
of a tuple in three variables, the Campbell–Hausdorff series of the four cofaces of `u`. This
file computes the functional `π` of Alekseev and Torossian on the term of degree two of that
tuple when `u = r / 2 + ⋯` with `r = (y, 0)` (proof of their Proposition 7.4):

* `KV.coeff_pair_tbr`, `KV.piTwo_tbr`: the terms of degree two of the bracket of two tuples
  that start in degree one, and the value of `π` on it, in terms of the coefficients of the
  letters;
* `KV.coeff_singleton_ins_of_sub_mem`: the coefficients of the letters in the cofaces of `u`;
* `KV.piTwo_bch`: `π(ch(a, b)) = π(a) + π(b) + π([a, b]) / 2` for the Campbell–Hausdorff series
  of two tuples that start in degree one;
* `KV.piTwo_of_tanExp_eq_pentagonSolution`: the term of degree two of `log Φ_F` has
  `π = 1 / 8`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### The functional `π` on brackets of tuples -/

/-- The coefficient of a word of length two in a member of the bracket of two tuples that start
in degree one, in terms of the coefficients of the letters in the members of the tuples. -/
theorem coeff_pair_tbr {n : ℕ} {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tupleDegGE K n 1)
    (hb : b ∈ tupleDegGE K n 1) (k p q : Fin n) :
    coeff [p, q] (tbr a b k) =
      coeff [p] (b k) * coeff [q] (a p) - coeff [q] (b k) * coeff [p] (a q) -
        (coeff [p] (a k) * coeff [q] (b p) - coeff [q] (a k) * coeff [p] (b q)) +
        (coeff [p] (a k) * coeff [q] (b k) - coeff [p] (b k) * coeff [q] (a k)) := by
  have ha0 : ∀ k, coeff [] (a k) = 0 := fun k =>
    mem_degreeGE_one_iff.mp (mem_tupleDegGE_iff.mp ha k)
  have hb0 : ∀ k, coeff [] (b k) = 0 := fun k =>
    mem_degreeGE_one_iff.mp (mem_tupleDegGE_iff.mp hb k)
  have key : ∀ c : Fin n → Ass K (Fin n), (∀ k, coeff [] (c k) = 0) → ∀ f : Ass K (Fin n),
      coeff [p, q] (tupleDer c f) =
        coeff [p] f * coeff [q] (c p) - coeff [q] f * coeff [p] (c q) := by
    intro c hc f
    rw [coeff_tupleDer_of_length_lt_three c hc f (by simp)]
    simp only [tupleDer_gen, map_sub, coeff_gen_mul, coeff_mul_gen]
    simp [mul_sub, Finset.sum_sub_distrib]
  have hmul : ∀ f g : Ass K (Fin n), coeff [] f = 0 → coeff [] g = 0 →
      coeff [p, q] (f * g) = coeff [p] f * coeff [q] g := by
    intro f g hf hg
    rw [coeff_mul]
    simp [Finset.sum_range_succ, hf, hg]
  simp only [tbr, map_add, map_sub]
  rw [key a ha0, key b hb0, hmul _ _ (ha0 k) (hb0 k), hmul _ _ (hb0 k) (ha0 k)]

/-- The functional `π` on the bracket of two tuples that start in degree one, in terms of the
coefficients of the letters in the members of the tuples. -/
theorem piTwo_tbr {a b : Fin 3 → Ass K (Fin 3)} (ha : a ∈ tupleDegGE K 3 1)
    (hb : b ∈ tupleDegGE K 3 1) :
    piTwo (tbr a b) =
      coeff [1] (b 0) * coeff [2] (a 1) - coeff [2] (b 0) * coeff [1] (a 2) -
        (coeff [1] (a 0) * coeff [2] (b 1) - coeff [2] (a 0) * coeff [1] (b 2)) +
        (coeff [1] (a 0) * coeff [2] (b 0) - coeff [1] (b 0) * coeff [2] (a 0)) +
      (coeff [2] (b 1) * coeff [0] (a 2) - coeff [0] (b 1) * coeff [2] (a 0) -
        (coeff [2] (a 1) * coeff [0] (b 2) - coeff [0] (a 1) * coeff [2] (b 0)) +
        (coeff [2] (a 1) * coeff [0] (b 1) - coeff [2] (b 1) * coeff [0] (a 1))) +
      (coeff [0] (b 2) * coeff [1] (a 0) - coeff [1] (b 2) * coeff [0] (a 1) -
        (coeff [0] (a 2) * coeff [1] (b 0) - coeff [1] (a 2) * coeff [0] (b 1)) +
        (coeff [0] (a 2) * coeff [1] (b 2) - coeff [0] (b 2) * coeff [1] (a 2))) := by
  rw [piTwo_apply, coeff_pair_tbr ha hb, coeff_pair_tbr ha hb, coeff_pair_tbr ha hb]

/-! ### The letters in the cofaces of `u = r / 2 + ⋯` -/

/-- The coefficients of the letters in the members of the cofaces of `r = (y, 0)`: the letter
`x_j` has coefficient one in the member at the strand `k` if `s` sends `k` to the first strand
and `j` to the second, and zero otherwise. -/
theorem coeff_singleton_ins_rTuple {n : ℕ} (s : Fin n → Option (Fin 2)) (k j : Fin n) :
    coeff [j] (ins s (rTuple K) k) = if s k = some 0 ∧ s j = some 1 then 1 else 0 := by
  cases hk : s k with
  | none => simp [ins_apply_of_eq_none (rTuple K) hk]
  | some l =>
    rw [coeff_ins_of_eq_some (rTuple K) hk]
    cases hj : s j with
    | none => simp [hj]
    | some l' => fin_cases l <;> fin_cases l' <;> simp [rTuple, coeff_gen, hj]

/-- If `u = r / 2` in degree one, the coefficients of the letters in the members of the cofaces
of `u` are half those of the cofaces of `r`. -/
theorem coeff_singleton_ins_of_sub_mem {n : ℕ} {u : Fin 2 → Ass K (Fin 2)}
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) (s : Fin n → Option (Fin 2))
    (k j : Fin n) :
    coeff [j] (ins s u k) = (2 : K)⁻¹ * if s k = some 0 ∧ s j = some 1 then 1 else 0 := by
  have h := mem_degreeGE_iff_coeff.mp (mem_tupleDegGE_iff.mp (ins_mem_tupleDegGE s h1) k) [j]
    (by simp)
  rw [ins_sub, ins_smul, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_eq_mul,
    sub_eq_zero, coeff_singleton_ins_rTuple] at h
  exact h

variable [CharZero K]

/-! ### The Campbell–Hausdorff series of tuples to second order -/

/-- The coefficients of the letters in the Campbell–Hausdorff series of two tuples that start in
degree one are the sums of the coefficients in the two tuples. -/
theorem coeff_singleton_bch {n : ℕ} {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tupleDegGE K n 1)
    (hb : b ∈ tupleDegGE K n 1) (k j : Fin n) :
    coeff [j] (bch a b k) = coeff [j] (a k) + coeff [j] (b k) := by
  have h := mem_degreeGE_iff_coeff.mp (mem_tupleDegGE_iff.mp (bch_sub_mem_tupleDegGE ha hb) k)
    [j] (by simp)
  have h2 := mem_degreeGE_iff_coeff.mp (mem_tupleDegGE_iff.mp (tbr_mem_tupleDegGE ha hb) k) [j]
    (by simp)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_sub, map_add, map_smul, h2,
    smul_zero, add_zero, sub_eq_zero] at h
  exact h

/-- The functional `π` on the Campbell–Hausdorff series of two tuples that start in degree one:
`π(ch(a, b)) = π(a) + π(b) + π([a, b]) / 2`. -/
theorem piTwo_bch {a b : Fin 3 → Ass K (Fin 3)} (ha : a ∈ tupleDegGE K 3 1)
    (hb : b ∈ tupleDegGE K 3 1) :
    piTwo (bch a b) = piTwo a + piTwo b + (2 : K)⁻¹ * piTwo (tbr a b) := by
  have h := piTwo_eq_zero_of_mem_tupleDegGE (bch_sub_mem_tupleDegGE ha hb)
  rw [map_sub, map_add, map_add, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h

/-! ### The term of degree two of `log Φ_F` -/

/-- The term of degree two of `log Φ_F` for `F = exp u` with `u = r / 2 + ⋯` has `π = 1 / 8`. -/
theorem piTwo_of_tanExp_eq_pentagonSolution {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) {φ : Fin 3 → Ass K (Fin 3)}
    (hφ : φ ∈ tder K 3) (h : tanExp φ = pentagonSolution u) :
    piTwo (homTuple 2 φ) = 1 / 8 := by
  have hd := tder_le_tupleDegGE_one (K := K) 3
  have m1 : -ins ![some 0, some 0, some 1] u ∈ tder K 3 := neg_mem (ins_mem_tder _ hu)
  have m2 : -ins ![some 0, some 1, none] u ∈ tder K 3 := neg_mem (ins_mem_tder _ hu)
  have m3 : ins ![none, some 0, some 1] u ∈ tder K 3 := ins_mem_tder _ hu
  have m4 : ins ![some 0, some 1, some 1] u ∈ tder K 3 := ins_mem_tder _ hu
  have mb1 := bch_mem_tder m1 m2
  have mb2 := bch_mem_tder mb1 m3
  have hφu : φ = bch (bch (bch (-ins ![some 0, some 0, some 1] u)
      (-ins ![some 0, some 1, none] u)) (ins ![none, some 0, some 1] u))
      (ins ![some 0, some 1, some 1] u) := by
    refine tanExp_injOn_tder hφ (bch_mem_tder mb2 m4) (h.trans ?_)
    rw [tanExp_bch (hd mb2) (hd m4), tanExp_bch (hd mb1) (hd m3), tanExp_bch (hd m1) (hd m2),
      pentagonSolution]
  have hsum : -piTwo (ins ![some 0, some 0, some 1] u) + -piTwo (ins ![some 0, some 1, none] u) +
      piTwo (ins ![none, some 0, some 1] u) + piTwo (ins ![some 0, some 1, some 1] u) = 0 := by
    rw [← piTwo_dTwo fun k => (mem_tder_iff.mp hu k).1, dTwo_apply]
    simp only [map_add, map_sub]
    ring
  rw [piTwo_homTuple_two, hφu, piTwo_bch (hd mb2) (hd m4), piTwo_bch (hd mb1) (hd m3),
    piTwo_bch (hd m1) (hd m2), piTwo_tbr (hd mb2) (hd m4), piTwo_tbr (hd mb1) (hd m3),
    piTwo_tbr (hd m1) (hd m2)]
  simp only [coeff_singleton_bch (hd mb1) (hd m3), coeff_singleton_bch (hd m1) (hd m2),
    Pi.neg_apply, map_neg, coeff_singleton_ins_of_sub_mem h1]
  generalize piTwo (ins ![some 0, some 0, some 1] u) = p1 at hsum ⊢
  generalize piTwo (ins ![some 0, some 1, none] u) = p2 at hsum ⊢
  generalize piTwo (ins ![none, some 0, some 1] u) = p3 at hsum ⊢
  generalize piTwo (ins ![some 0, some 1, some 1] u) = p4 at hsum ⊢
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, and_self, ↓reduceIte, mul_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_neg, neg_mul, neg_neg, reduceCtorEq, and_false, mul_zero, neg_zero,
    Option.some.injEq, one_ne_zero, zero_ne_one, sub_zero, and_true, sub_self, zero_sub,
    add_neg_cancel, zero_mul, add_zero, zero_add, sub_neg_eq_add, neg_add_cancel, one_div]
  linear_combination hsum

end KV
