/-
Positivity of the Ocneanu trace on positive words.
-/
import Canon.Lemmas.Hecke.OcneanuTrace
import Mathlib.Algebra.Order.Ring.Int

/-!
# Positivity of the Ocneanu trace on positive words

Over an ordered ring, with non-negative coefficients `a`, `b` of the quadratic relation, the
positive combinations of the standard coset forms are closed under left multiplication by the
generators.  So the Ocneanu trace with a non-negative parameter is non-negative on every product
of generators, and it is positive when the parameter and `b` are units that are positive.

## Main definitions

* `HeckeAlgebraB.Induced.IsPositive`: positive combinations of the standard forms.

## Main results

* `HeckeAlgebraB.Induced.trGen_nonneg`, `HeckeAlgebraB.Induced.trGen_pos`.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- For `b = 1` the generators are left regular. -/
theorem prod_mul_ne_zero (hb1 : b = 1) {m : ℕ} (l : List ℕ) (hl : ∀ i ∈ l, i < m)
    {x : HeckeAlgebraB R a b (m + 1)} (hx : x ≠ 0) : (l.map (gen m)).prod * x ≠ 0 := by
  induction l with
  | nil => simpa using hx
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    have hi := hl i List.mem_cons_self
    intro h
    refine ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) ?_
    have h' : (gen m i - a • 1) * (gen m i : HeckeAlgebraB R a b (m + 1)) = 1 := by
      rw [sub_mul, gen_sq hi, smul_mul_assoc, one_mul, hb1, one_smul, add_sub_cancel_left]
    rw [← one_mul ((l.map (gen m)).prod * x), ← h', mul_assoc, h, mul_zero]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- An element is positive when its coordinates in the standard coset forms, down to one strand,
are all non-negative. -/
def IsPositive : (m : ℕ) → HeckeAlgebraB R a b (m + 1) → Prop
  | 0, x => ∃ r, 0 ≤ r ∧ x = algebraMap R _ r
  | m + 1, x => ∃ v : ℕ → HeckeAlgebraB R a b (m + 1),
      (∀ q, q < m + 2 → IsPositive m (v q)) ∧ Phi m v = x

omit [IsStrictOrderedRing R] in
/-- Zero is positive. -/
theorem isPositive_zero : ∀ m, IsPositive m (0 : HeckeAlgebraB R a b (m + 1))
  | 0 => ⟨0, le_rfl, (map_zero _).symm⟩
  | m + 1 => ⟨0, fun _ _ => isPositive_zero m, map_zero (Phi m)⟩

/-- One is positive. -/
theorem isPositive_one : ∀ m, IsPositive m (1 : HeckeAlgebraB R a b (m + 1))
  | 0 => ⟨1, zero_le_one, (map_one _).symm⟩
  | m + 1 => ⟨Pi.single (m + 1) 1, fun q _ => by
      rcases eq_or_ne q (m + 1) with rfl | h
      · rw [Pi.single_eq_same]
        exact isPositive_one m
      · rw [Pi.single_eq_of_ne h]
        exact isPositive_zero m, Phi_e0 m⟩

/-- A sum of positive elements is positive. -/
theorem IsPositive.add : ∀ {m : ℕ} {x y : HeckeAlgebraB R a b (m + 1)},
    IsPositive m x → IsPositive m y → IsPositive m (x + y)
  | 0, _, _, ⟨r, hr, hx⟩, ⟨s, hs, hy⟩ => ⟨r + s, add_nonneg hr hs, by rw [hx, hy, map_add]⟩
  | m + 1, _, _, ⟨v, hv, hx⟩, ⟨w, hw, hy⟩ =>
    ⟨v + w, fun q hq => IsPositive.add (hv q hq) (hw q hq), by rw [map_add, hx, hy]⟩

/-- A non-negative multiple of a positive element is positive. -/
theorem IsPositive.smul {c : R} (hc : 0 ≤ c) : ∀ {m : ℕ} {x : HeckeAlgebraB R a b (m + 1)},
    IsPositive m x → IsPositive m (c • x)
  | 0, _, ⟨r, hr, hx⟩ => ⟨c * r, mul_nonneg hc hr, by rw [hx, map_mul, Algebra.smul_def]⟩
  | m + 1, _, ⟨v, hv, hx⟩ =>
    ⟨c • v, fun q hq => IsPositive.smul hc (hv q hq), by rw [map_smul, hx]⟩

variable (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

/-- A generator times a positive element is positive. -/
theorem IsPositive.gen_mul : ∀ {m i : ℕ} (_ : i < m) {x : HeckeAlgebraB R a b (m + 1)},
    IsPositive m x → IsPositive m (gen m i * x)
  | 0, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, j, hj, _, ⟨v, hv, hx⟩ => by
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    refine ⟨Lraw m j v, fun q hq => ?_, by rw [Phi_Lraw hj', hx]⟩
    rcases lt_trichotomy q j with h | h | h
    · rw [Lraw_lt h]
      exact IsPositive.gen_mul (by omega) (hv q hq)
    · subst h
      rw [Lraw_self]
      exact ((hv q hq).smul ha).add (hv (q + 1) (by omega))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · subst h'
        rw [Lraw_succ]
        exact (hv j (by omega)).smul hb
      · rw [Lraw_gt (by omega)]
        exact IsPositive.gen_mul (by omega) (hv q hq)

/-- A product of generators times a positive element is positive. -/
theorem IsPositive.prod_mul {m : ℕ} (l : List ℕ) (hl : ∀ i ∈ l, i < m)
    {x : HeckeAlgebraB R a b (m + 1)} (hx : IsPositive m x) :
    IsPositive m ((l.map (gen m)).prod * x) := by
  induction l with
  | nil => simpa using hx
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact IsPositive.gen_mul ha hb (hl i List.mem_cons_self)
      (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

/-- The trace with a non-negative parameter is non-negative on positive elements. -/
theorem trGen_nonneg {τ : R} (hτ : 0 ≤ τ) : ∀ {m : ℕ} {x : HeckeAlgebraB R a b (m + 1)},
    IsPositive m x → 0 ≤ trGen τ m x
  | 0, _, ⟨r, hr, hx⟩ => by
    rw [hx]
    simpa [trGen] using hr
  | m + 1, _, ⟨v, hv, hx⟩ => by
    rw [← hx, Phi_apply, map_sum]
    refine Finset.sum_nonneg fun p hp => ?_
    have hp' := Finset.mem_range.1 hp
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp') with rfl | h
    · rw [cw_of_le le_rfl, one_mul, trGen_up]
      exact trGen_nonneg hτ (hv _ hp')
    · rw [cw_succ_eq (by omega), trGen_mid]
      exact mul_nonneg hτ (trGen_nonneg hτ
        (IsPositive.prod_mul ha hb _ (fun i hi => by
          have := List.mem_range'_1.1 hi
          omega) (hv _ hp')))

/-- For `b = 1` the trace with a positive parameter is positive on non-zero positive elements. -/
theorem trGen_pos (hb1 : b = 1) {τ : R} (hτ : 0 < τ) :
    ∀ {m : ℕ} {x : HeckeAlgebraB R a b (m + 1)}, IsPositive m x → x ≠ 0 → 0 < trGen τ m x
  | 0, _, ⟨r, hr, hx⟩, hne => by
    rw [hx] at hne ⊢
    have hr0 : r ≠ 0 := fun h => hne (by rw [h, map_zero])
    simpa [trGen] using lt_of_le_of_ne hr hr0.symm
  | m + 1, _, ⟨v, hv, hx⟩, hne => by
    obtain ⟨q, hq, hvq⟩ : ∃ q, q < m + 2 ∧ v q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hne ?_
      rw [← hx, Phi_apply]
      exact Finset.sum_eq_zero fun q hq => by
        rw [hcon q (Finset.mem_range.1 hq), map_zero, mul_zero]
    rw [← hx, Phi_apply, map_sum]
    refine Finset.sum_pos' (fun p hp => ?_) ⟨q, Finset.mem_range.2 hq, ?_⟩
    · have hp' := Finset.mem_range.1 hp
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp') with rfl | h
      · rw [cw_of_le le_rfl, one_mul, trGen_up]
        exact trGen_nonneg ha hb hτ.le (hv _ hp')
      · rw [cw_succ_eq (by omega), trGen_mid]
        exact mul_nonneg hτ.le (trGen_nonneg ha hb hτ.le
          (IsPositive.prod_mul ha hb _ (fun i hi => by
            have := List.mem_range'_1.1 hi
            omega) (hv _ hp')))
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | h
      · rw [cw_of_le le_rfl, one_mul, trGen_up]
        exact trGen_pos hb1 hτ (hv _ hq) hvq
      · rw [cw_succ_eq (by omega), trGen_mid]
        have hl : ∀ i ∈ List.range' q (m - q), i < m := fun i hi => by
          have := List.mem_range'_1.1 hi
          omega
        exact mul_pos hτ (trGen_pos hb1 hτ (IsPositive.prod_mul ha hb _ hl (hv _ hq))
          (prod_mul_ne_zero hb1 _ hl hvq))

end Induced

end HeckeAlgebraB
