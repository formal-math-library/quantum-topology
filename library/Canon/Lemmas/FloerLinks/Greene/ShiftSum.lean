/-
The sum of the greatest shifts of a linear lattice over its classes.
-/
import Canon.Lemmas.FloerLinks.Greene.ShiftMaximum
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# The sum of the greatest shifts

The greatest shifts of the linear lattice of a string with numerator `p` and denominator `q` sum
over the `p` characteristic classes to `-p s(q, p)`, `s` the Dedekind sum: the recursion on the
string is the reciprocity law.

## Main results

* `FloerLinks.Greene.sum_maxShift`: the sum.
-/

namespace FloerLinks.Greene

open Finset _root_.Greene

/-- A sum over whole periods. -/
theorem sum_range_mul_periodic {q : ℕ} (f : ℤ → ℚ) (hf : ∀ x, f (x + 2 * q) = f x) (c : ℤ) :
    ∀ m : ℕ, ∑ k ∈ range (m * q), f (c + 2 * k) = m * ∑ k ∈ range q, f (c + 2 * k)
  | 0 => by simp
  | m + 1 => by
    have e : ∀ (j : ℕ) (x : ℤ), f (x + 2 * (j * q : ℤ)) = f x := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        intro x
        rw [← ih x, ← hf (x + 2 * (j * q : ℤ))]
        congr 1
        push_cast
        ring
    rw [Nat.succ_mul, sum_range_add, sum_range_mul_periodic f hf c m]
    push_cast
    have e' : ∀ k : ℕ, f (c + 2 * (m * q + k : ℤ)) = f (c + 2 * k) := fun k => by
      rw [show c + 2 * (m * q + k : ℤ) = c + 2 * k + 2 * (m * q : ℤ) by ring, e m]
    simp only [e']
    ring

/-- A whole period may start at any class. -/
theorem sum_range_shift_periodic {q : ℕ} (f : ℤ → ℚ) (hf : ∀ x, f (x + 2 * q) = f x) (c : ℤ) :
    ∀ r : ℕ, ∑ k ∈ range q, f (c + 2 * r + 2 * k) = ∑ k ∈ range q, f (c + 2 * k)
  | 0 => by simp
  | r + 1 => by
    rw [← sum_range_shift_periodic f hf c r]
    have h1 := sum_range_succ (fun k : ℕ => f (c + 2 * r + 2 * k)) q
    have h2 := sum_range_succ' (fun k : ℕ => f (c + 2 * r + 2 * k)) q
    have e : f (c + 2 * r + 2 * (q : ℤ)) = f (c + 2 * r + 2 * ((0 : ℕ) : ℤ)) := by simp [hf]
    have e' : ∀ k : ℕ,
        f (c + 2 * ((r + 1 : ℕ) : ℤ) + 2 * k) = f (c + 2 * r + 2 * ((k + 1 : ℕ) : ℤ)) :=
      fun k => by congr 1; push_cast; ring
    simp only [e']
    linarith

/-- The sum of the first squares. -/
theorem sum_range_square (A P : ℚ) :
    ∀ m : ℕ, ∑ k ∈ range m, (1 - (A + 2 * k) ^ 2 / P) / 4 =
      m / 4 - (m * A ^ 2 + 2 * A * m * (m - 1) + 2 / 3 * m * (m - 1) * (2 * m - 1)) / (4 * P)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_range_square A P m]
    push_cast
    ring

variable {a : ℤ} {l : List ℤ}

/-- The sum of the greatest shifts over the first `m` classes of the window. -/
noncomputable def windowSum (l : List ℤ) (m : ℕ) : ℚ :=
  ∑ k ∈ range m, maxShift l (1 - num l - den l + 2 * k)

/-- The first `m` classes of the window, `m ≤ p`, by the first square. -/
theorem windowSum_cons (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) {m : ℕ} (hm : (m : ℤ) ≤ num (a :: l)) :
    windowSum (a :: l) m =
      (m : ℚ) / 4 - (m * ((1 - num (a :: l) - num l : ℤ) : ℚ) ^ 2 +
          2 * ((1 - num (a :: l) - num l : ℤ) : ℚ) * m * (m - 1) +
          2 / 3 * m * (m - 1) * (2 * m - 1)) / (4 * (num (a :: l) * num l)) +
        ∑ k ∈ range m, maxShift l (1 + den l - num l + 2 * k) := by
  have hq : 0 < num l := num_pos l fun x hx => hl x (List.mem_cons_of_mem a hx)
  rw [windowSum, ← sum_range_square, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : (k : ℤ) < m := by exact_mod_cast mem_range.1 hk
  rw [maxShift_cons hl (by rw [Int.even_iff]; omega) (by rw [den_cons, abs_lt]; omega),
    firstSquareShift]
  rw [maxShift_congr (l := l) (N' := 1 + den l - num l + 2 * k)
    ⟨0, by rw [num_cons, den_cons]; ring⟩, den_cons]
  push_cast
  ring

/-- The whole window of `a :: l`. -/
theorem windowSum_cons_full (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) :
    windowSum (a :: l) (num (a :: l)).toNat =
      (num (a :: l) : ℚ) / 4 - (num l ^ 2 + ((num (a :: l) : ℚ) ^ 2 - 1) / 3) / (4 * num l) +
        a * windowSum l (num l).toNat - windowSum l (den l).toNat := by
  have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
  obtain ⟨hr, hrq⟩ := den_nonneg_and_lt_num l hl'
  have hq := num_pos l hl'
  have hp := num_pos _ hl
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, by have := hl a List.mem_cons_self; omega⟩
  obtain ⟨q, hq'⟩ : ∃ q : ℕ, num l = q := ⟨(num l).toNat, by omega⟩
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, den l = r := ⟨(den l).toNat, by omega⟩
  have hpn : ((num ((a' : ℤ) :: l)).toNat : ℤ) = num ((a' : ℤ) :: l) := Int.toNat_of_nonneg hp.le
  have hsplit : a' * q = (num ((a' : ℤ) :: l)).toNat + r := by
    zify; rw [hpn, num_cons, hq', hr']; ring
  have hper : ∀ x, maxShift l (x + 2 * q) = maxShift l x := fun x =>
    maxShift_congr ⟨1, by rw [hq']; ring⟩
  have hwhole := sum_range_mul_periodic (maxShift l) hper (1 + den l - num l) a'
  rw [hsplit, sum_range_add] at hwhole
  have hstart : ∑ k ∈ range q, maxShift l (1 + den l - num l + 2 * k) =
      windowSum l (num l).toNat := by
    rw [windowSum, show (num l).toNat = q by omega,
      ← sum_range_shift_periodic (maxShift l) hper (1 - num l - den l) r]
    exact sum_congr rfl fun k _ => congrArg _ (by rw [hr']; ring)
  have hend : ∑ k ∈ range r,
      maxShift l (1 + den l - num l + 2 * ((((num ((a' : ℤ) :: l)).toNat + k : ℕ)) : ℤ)) =
        windowSum l (den l).toNat := by
    rw [windowSum, show (den l).toNat = r by omega]
    refine sum_congr rfl fun k _ => maxShift_congr ⟨a', ?_⟩
    push_cast
    rw [hpn, num_cons]
    ring
  rw [hstart, hend] at hwhole
  rw [windowSum_cons hl hpn.le]
  have hp' : (num ((a' : ℤ) :: l) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq'' : (num l : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpq : (((num ((a' : ℤ) :: l)).toNat : ℕ) : ℚ) = num ((a' : ℤ) :: l) := by exact_mod_cast hpn
  rw [hpq, eq_sub_of_add_eq hwhole]
  push_cast
  field_simp
  ring

/-- The first `q` classes of the window of `a :: l`. -/
theorem windowSum_cons_den (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) :
    windowSum (a :: l) (num l).toNat =
      (num l : ℚ) / 4 - (num (a :: l) ^ 2 + ((num l : ℚ) ^ 2 - 1) / 3) / (4 * num (a :: l)) +
        windowSum l (num l).toNat := by
  have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
  obtain ⟨hr, hrq⟩ := den_nonneg_and_lt_num l hl'
  have hq := num_pos l hl'
  have hp := num_pos _ hl
  have hqp := (den_nonneg_and_lt_num _ hl).2
  rw [den_cons] at hqp
  have hqn : ((num l).toNat : ℤ) = num l := Int.toNat_of_nonneg hq.le
  rw [windowSum_cons hl (by omega)]
  have hstart : ∑ k ∈ range (num l).toNat, maxShift l (1 + den l - num l + 2 * k) =
      windowSum l (num l).toNat := by
    rw [windowSum, ← sum_range_shift_periodic (maxShift l)
      (fun x => maxShift_congr ⟨1, by rw [hqn]; ring⟩) (1 - num l - den l) (den l).toNat]
    exact sum_congr rfl fun k _ => congrArg _ (by rw [Int.toNat_of_nonneg hr]; ring)
  have hp' : (num (a :: l) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (num l : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hstart, show (((num l).toNat : ℕ) : ℚ) = num l by exact_mod_cast hqn]
  push_cast
  field_simp
  ring

/-- One step of reciprocity. -/
theorem dedekindSum_cons (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) :
    dedekindSum (den (a :: l)) (num (a :: l)).toNat = dedekindSum (den l) (num l).toNat +
      ((num (a :: l) : ℚ) ^ 2 + (num l : ℚ) ^ 2 + 1 - 3 * num (a :: l) * num l) /
        (12 * (num (a :: l) * num l)) := by
  have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, num (a :: l) = p :=
    ⟨(num (a :: l)).toNat, by have := num_pos _ hl; omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, num l = q := ⟨(num l).toNat, by have := num_pos _ hl'; omega⟩
  have hq0 : 0 < q := by have := num_pos _ hl'; omega
  have hp0 : 0 < p := by have := num_pos _ hl; omega
  have hc : q.Coprime p := by
    have h := isCoprime_num_den (a :: l)
    rw [den_cons, hp, hq, Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at h
    exact Nat.Coprime.symm h
  have h := dedekindSum_reciprocity hq0 hp0 hc
  have hper : dedekindSum (p : ℤ) q = -dedekindSum (den l) q := by
    rw [← dedekindSum_neg, ← dedekindSum_add_intCast_mul (-den l) a q, ← hp, num_cons, hq]
    congr 1
    ring
  rw [den_cons, hp, hq, Int.toNat_natCast, Int.toNat_natCast]
  rw [hper] at h
  push_cast at h ⊢
  field_simp at h ⊢
  linarith

/-- **The sum of the greatest shifts** over the classes is `-p s(q, p)`. -/
theorem sum_maxShift : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) →
    windowSum l (num l).toNat = -(num l : ℚ) * dedekindSum (den l) (num l).toNat
  | [], _ => by simp [windowSum, maxShift, dedekindSum]
  | [a], hl => by
    rw [windowSum_cons_full hl, dedekindSum_cons hl]
    simp [windowSum, maxShift, dedekindSum, num_cons]
    have : (a : ℚ) ≠ 0 := by
      have := hl a List.mem_cons_self
      exact_mod_cast (show a ≠ 0 by omega)
    field_simp
    ring
  | a :: b :: l, hl => by
    have hl' : ∀ x ∈ b :: l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hl'' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl' x (List.mem_cons_of_mem b hx)
    rw [windowSum_cons_full hl, sum_maxShift (b :: l) hl', dedekindSum_cons hl]
    conv_lhs => arg 2; rw [den_cons, windowSum_cons_den hl', sum_maxShift l hl'']
    rw [dedekindSum_cons hl']
    have hp : (num (a :: b :: l) : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl).ne'
    have hq : (num (b :: l) : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl').ne'
    have hr : (num l : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl'').ne'
    field_simp
    rw [num_cons a, den_cons]
    push_cast
    ring

end FloerLinks.Greene
