/-
Straight lines and turning lines.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordPassages
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Straight lines

For coprime `p` and `q` the squares met by a straight line that goes up by `p` while it goes to the
right by `q` are coded by a periodic line.  Turning lines run round one corner of the squares for
ever.

## Main definitions

* `Words.lineX`, `Words.lineY`: the squares of a line.
* `Words.IsLine`: lines of reduced cyclic words, with their classes.
* `Words.ray`: the straight line of a direction.
* `Words.IsStraight`, `Words.IsTurning`: straight lines and turning lines.

## Main results

* `Words.passes_symm`: passages of two lines over each other.
* `Words.lineX_ray`, `Words.lineY_ray`: the squares of a straight line.
* `Words.passes_ray_neg`: a straight line read backwards.
-/

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {σ n m : ℤ} {T : ℕ}

/-! ### Passages -/

/-- A line read backwards twice. -/
theorem backwards_backwards (a : ℤ → ZMod 4) : backwards (backwards a) = a := by
  ext n
  rw [backwards, backwards, neg_neg, add_two_add_two]

/-- A passage seen from the other line. -/
theorem IsPassage.symm (hσ : σ = 1 ∨ σ = -1) (h : IsPassage σ a b n m T) :
    IsPassage (-σ) b a m n T := by
  have h1 := h.start
  have h2 := h.finish
  refine ⟨fun t ht => (h.eq t ht).symm, ?_, ?_⟩
  · rcases T with - | T
    · rw [Nat.cast_zero, add_zero, add_zero] at h2
      rw [neg_neg]
      exact ((turn_alternate hσ _ _ _ _).1 ⟨h1, h2⟩).1
    · have h3 := h.eq 0 T.succ_pos
      rw [Nat.cast_zero, add_zero, add_zero] at h3
      rw [← h3, turn_reverse, h1]
  · rcases T with - | T
    · rw [Nat.cast_zero, add_zero, add_zero] at h2 ⊢
      exact ((turn_alternate hσ _ _ _ _).1 ⟨h1, h2⟩).2
    · have h3 := h.eq T T.lt_succ_self
      have e : ∀ n : ℤ, n + (T + 1 : ℕ) = n + 1 + T := fun n => by push_cast; ring
      rw [e, e] at h2 ⊢
      rw [← h3, turn_swap, h2]

/-- A passage read backwards. -/
theorem IsPassage.backwards (h : IsPassage σ a b n m T) :
    IsPassage σ (backwards a) (backwards b) (-(n + T + 1)) (-(m + T + 1)) T := by
  have key : ∀ a b c : ZMod 4, turn b a c = -turn a b c := by decide
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h1 := h.eq (T - 1 - t) (by omega)
    have e : ∀ n : ℤ, -(-(n + T + 1) + 1 + t) = n + 1 + (T - 1 - t : ℕ) := fun n => by omega
    rw [Words.backwards, Words.backwards, e, e, h1]
  · rw [Words.backwards, Words.backwards, Words.backwards, add_two_add_two, add_two_add_two, neg_neg,
      neg_neg, show -(-(n + T + 1) + 1) = n + T by ring, key, h.finish]
  · rw [Words.backwards, Words.backwards, Words.backwards, add_two_add_two,
      show -(-(n + T + 1) + T) = n + 1 by ring, show -(-(n + T + 1) + T + 1) = n by ring,
      show -(-(m + T + 1) + T + 1) = m by ring, key, h.start, neg_neg]

/-- **Passages of two lines over each other.** -/
theorem passes_symm (hσ : σ = 1 ∨ σ = -1) : Passes σ a b ↔ Passes (-σ) b a := by
  have key : ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 → ∀ {a b : ℤ → ZMod 4},
      Passes σ a b → Passes (-σ) b a := by
    rintro σ hσ a b (⟨n, m, T, h⟩ | ⟨n, m, T, h⟩)
    · exact Or.inl ⟨m, n, T, h.symm hσ⟩
    · have h1 := (h.symm (by omega)).backwards
      rw [backwards_backwards] at h1
      exact Or.inr ⟨_, _, T, h1⟩
  refine ⟨key hσ, fun h => ?_⟩
  have := key (by omega) h
  rwa [neg_neg] at this

/-- Passages over a line read backwards. -/
theorem passes_backwards : Passes σ a (backwards b) ↔ Passes (-σ) a b := by
  rw [Passes, Passes, backwards_backwards, neg_neg]
  exact or_comm

/-- Passages do not depend on the starting point. -/
theorem passes_shift (k : ℤ) : Passes σ (fun n => a (n + k)) b ↔ Passes σ a b := by
  have key : ∀ {σ : ℤ} {a b : ℤ → ZMod 4} {n m k : ℤ} {T : ℕ},
      IsPassage σ (fun n => a (n + k)) b n m T ↔ IsPassage σ a b (n + k) m T :=
    fun {σ a b n m k T} => by
    have e : ∀ s : ℤ, n + s + k = n + k + s := fun s => by ring
    have e' : ∀ s t : ℤ, n + s + t + k = n + k + s + t := fun s t => by ring
    constructor
    · rintro ⟨h1, h2, h3⟩
      simp only [e, e'] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> simpa only [e, e']
  have e : ∀ {σ : ℤ} {b : ℤ → ZMod 4}, (∃ n m T, IsPassage σ (fun n => a (n + k)) b n m T) ↔
      ∃ n m T, IsPassage σ a b n m T := fun {σ b} =>
    ⟨fun ⟨n, m, T, h⟩ => ⟨n + k, m, T, key.1 h⟩,
      fun ⟨n, m, T, h⟩ => ⟨n - k, m, T, key.2 (by rwa [sub_add_cancel])⟩⟩
  rw [Passes, Passes, e, e]

/-! ### The squares of a line -/

/-- The sums of the values of a function from zero on. -/
def primitive (f : ℤ → ℤ) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, f i
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), f (-i - 1)

/-- The differences of the sums are the values. -/
theorem primitive_add_one (f : ℤ → ℤ) (n : ℤ) : primitive f (n + 1) = primitive f n + f n := by
  rcases n with n | n
  · exact Finset.sum_range_succ (fun i : ℕ => f i) n
  · rcases n with - | n
    · simp [primitive]
    · have e : Int.negSucc (n + 1) = -((n + 1 : ℕ) : ℤ) - 1 := by
        rw [Int.negSucc_eq]; push_cast; ring
      show -∑ i ∈ Finset.range (n + 1), f (-i - 1) =
        -∑ i ∈ Finset.range (n + 1 + 1), f (-i - 1) + f (Int.negSucc (n + 1))
      rw [Finset.sum_range_succ _ (n + 1), e]
      ring

/-- A function that starts at zero and has the right differences is the function of the sums. -/
theorem primitive_eq {f g : ℤ → ℤ} (h0 : g 0 = 0) (h : ∀ n, g (n + 1) = g n + f n) :
    primitive f = g := by
  ext n
  induction n using Int.induction_on with
  | zero => exact h0.symm
  | succ n ih => rw [primitive_add_one, ih, h]
  | pred n ih =>
    have h1 := primitive_add_one f (-n - 1)
    have h2 := h (-n - 1)
    rw [sub_add_cancel] at h1 h2
    omega

/-- The horizontal places of the squares of a line. -/
def lineX (a : ℤ → ZMod 4) : ℤ → ℤ :=
  primitive fun n => stepX (a n)

/-- The vertical places of the squares of a line. -/
def lineY (a : ℤ → ZMod 4) : ℤ → ℤ :=
  primitive fun n => stepY (a n)

/-- The squares of a line. -/
theorem isWalk_line (a : ℤ → ZMod 4) : IsWalk a (lineX a) (lineY a) :=
  ⟨fun _ => primitive_add_one _ _, fun _ => primitive_add_one _ _⟩

/-! ### Lines of cyclic words -/

/-- The line `a` repeats a reduced cyclic word that goes up by `d 0` and to the right by `d 1`. -/
def IsLine (d : Fin 2 → ℤ) (a : ℤ → ZMod 4) : Prop :=
  IsReducedLine a ∧ ∃ N > 0, Function.Periodic a N ∧ lineY a N = d 0 ∧ lineX a N = d 1

section periodic

variable {a : ℤ → ZMod 4} {N : ℤ} (ha : Function.Periodic a N)

include ha

/-- The sums of a periodic function grow by one amount over a period. -/
theorem primitive_add_period (f : ZMod 4 → ℤ) (n : ℤ) :
    primitive (fun i => f (a i)) (n + N) =
      primitive (fun i => f (a i)) n + primitive (fun i => f (a i)) N := by
  have key : ∀ n, primitive (fun i => f (a i)) (n + 1 + N) - primitive (fun i => f (a i)) (n + 1) =
      primitive (fun i => f (a i)) (n + N) - primitive (fun i => f (a i)) n := fun n => by
    rw [add_right_comm, primitive_add_one, primitive_add_one, ha n]
    ring
  have h0 : primitive (fun i => f (a i)) 0 = 0 := rfl
  induction n using Int.induction_on with
  | zero => rw [zero_add, h0, zero_add]
  | succ n ih => have := key n; omega
  | pred n ih => have := key (-n - 1); rw [sub_add_cancel] at this; omega

/-- The sums of a periodic function over several periods. -/
theorem primitive_add_mul_period (f : ZMod 4 → ℤ) (n b : ℤ) :
    primitive (fun i => f (a i)) (n + b * N) =
      primitive (fun i => f (a i)) n + b * primitive (fun i => f (a i)) N := by
  induction b using Int.induction_on with
  | zero => simp
  | succ b ih =>
    have := primitive_add_period ha f (n + b * N)
    rw [add_mul, one_mul, ← add_assoc, this, ih]
    ring
  | pred b ih =>
    have := primitive_add_period ha f (n + (-b - 1) * N)
    rw [show n + (-b - 1) * N + N = n + -b * N by ring] at this
    linarith

/-- The horizontal places move on by a period. -/
theorem lineX_add_mul_period (n b : ℤ) :
    lineX a (n + b * N) = lineX a n + b * lineX a N :=
  primitive_add_mul_period ha stepX n b

/-- The heights move on by a period. -/
theorem lineY_add_mul_period (n b : ℤ) :
    lineY a (n + b * N) = lineY a n + b * lineY a N :=
  primitive_add_mul_period ha stepY n b

/-- Periods of the line. -/
theorem apply_add_mul_period (n b : ℤ) : a (n + b * N) = a n := by
  simpa using ha.int_mul b n

end periodic

/-! ### Straight lines -/

/-- The straight line that goes up by `v 0` while it goes to the right by `v 1`. -/
def ray (v : Fin 2 → ℤ) (n : ℤ) : ZMod 4 :=
  if |v 0| * n % (|v 0| + |v 1|) < |v 1| then if 0 < v 1 then 3 else 1 else if 0 < v 0 then 2 else 0

/-- The line `a` is the straight line of the direction `v`. -/
def IsStraight (v : Fin 2 → ℤ) (a : ℤ → ZMod 4) : Prop :=
  IsCoprime (v 0) (v 1) ∧ ∃ m, ∀ n, a n = ray v (n + m)

/-- The line `a` runs round a corner. -/
def IsTurning (a : ℤ → ZMod 4) : Prop :=
  (∀ n, a (n + 1) = a n + 1) ∨ ∀ n, a (n + 1) = a n - 1

/-- Turning lines do not pass over any line. -/
theorem IsTurning.not_passes (h : IsTurning a) (hσ : σ = 1 ∨ σ = -1) : ¬ Passes σ a b := by
  have key : ∀ d x : ZMod 4, turn (d + 2) (d + 1) x ≠ 1 ∧ turn (d + 2) (d - 1) x ≠ -1 := by decide
  have : ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 → ∀ {b : ℤ → ZMod 4} {n m : ℤ} {T : ℕ},
      ¬ IsPassage σ a b n m T := fun {σ} hσ {b n m T} hp => by
    have h1 := hp.start
    have h2 := hp.finish
    rcases h with h | h
    · rw [h] at h1 h2
      rcases hσ with rfl | rfl
      · exact (key _ _).1 h2
      · exact (key _ _).1 h1
    · rw [h] at h1 h2
      rcases hσ with rfl | rfl
      · exact (key _ _).2 h1
      · exact (key _ _).2 h2
  rintro (⟨n, m, T, hp⟩ | ⟨n, m, T, hp⟩)
  · exact this hσ hp
  · exact this (by omega) hp

section ray

variable {v : Fin 2 → ℤ}

/-- The steps of a straight line. -/
theorem ray_cases (v : Fin 2 → ℤ) (n : ℤ) : ray v n = (if 0 < v 1 then 3 else 1) ∨
    ray v n = if 0 < v 0 then 2 else 0 := by
  rw [ray]
  split_ifs <;> simp

/-- Straight lines do not turn back. -/
theorem isReducedLine_ray (v : Fin 2 → ℤ) : IsReducedLine (ray v) := fun n => by
  rcases ray_cases v n with h | h <;> rcases ray_cases v (n + 1) with h' | h' <;> rw [h, h'] <;>
    split_ifs <;> decide

/-- Coprime numbers are not both zero. -/
theorem ne_zero_of_isCoprime (hv : IsCoprime (v 0) (v 1)) : v ≠ 0 := fun h =>
  not_isCoprime_zero_zero (R := ℤ) (by simpa [h] using hv)

/-- The period of a straight line. -/
theorem period_pos (hv : v ≠ 0) : 0 < |v 0| + |v 1| := by
  have h0 := abs_nonneg (v 0)
  have h1 := abs_nonneg (v 1)
  refine lt_of_le_of_ne (by omega) fun h => hv ?_
  ext i
  fin_cases i
  · exact abs_eq_zero.1 (show |v 0| = 0 by omega)
  · exact abs_eq_zero.1 (show |v 1| = 0 by omega)

/-- The number of vertical steps of a straight line. -/
theorem ray_step (hv : v ≠ 0) (n : ℤ) : |v 0| * (n + 1) / (|v 0| + |v 1|) =
    |v 0| * n / (|v 0| + |v 1|) + if |v 0| * n % (|v 0| + |v 1|) < |v 1| then 0 else 1 := by
  have hN := period_pos hv
  have h0 := abs_nonneg (v 0)
  have h0' := abs_nonneg (v 1)
  have h1 := Int.emod_nonneg (|v 0| * n) hN.ne'
  have h2 := Int.emod_lt_of_pos (|v 0| * n) hN
  have h3 := Int.mul_ediv_add_emod (|v 0| * n) (|v 0| + |v 1|)
  split_ifs with h
  · exact ((Int.ediv_emod_unique hN (r := |v 0| * n % (|v 0| + |v 1|) + |v 0|)).2
      ⟨by linarith, by omega, by omega⟩).1
  · exact ((Int.ediv_emod_unique hN (r := |v 0| * n % (|v 0| + |v 1|) - |v 1|)).2
      ⟨by linarith, by omega, by omega⟩).1

/-- The heights of the squares of a straight line. -/
theorem lineY_ray (hv : v ≠ 0) (n : ℤ) :
    lineY (ray v) n = (v 0).sign * (|v 0| * n / (|v 0| + |v 1|)) := by
  refine congrFun (primitive_eq (g := fun n => (v 0).sign * (|v 0| * n / (|v 0| + |v 1|)))
    (by simp) fun n => ?_) n
  have hN := period_pos hv
  have h2 := Int.emod_lt_of_pos (|v 0| * n) hN
  have key : ∀ p : Prop, [Decidable p] → stepY (if p then 3 else 1) = 0 := fun p _ => by
    split_ifs <;> rfl
  rw [ray_step hv, ray, mul_add]
  congr 1
  by_cases h : |v 0| * n % (|v 0| + |v 1|) < |v 1|
  · rw [if_pos h, if_pos h, key, mul_zero]
  · rw [if_neg h, if_neg h, mul_one]
    rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
    · rw [Int.sign_eq_neg_one_of_neg h0, if_neg h0.not_gt]
      rfl
    · have := abs_eq_zero.2 h0
      omega
    · rw [Int.sign_eq_one_of_pos h0, if_pos h0]
      rfl

/-- The horizontal places of the squares of a straight line. -/
theorem lineX_ray (hv : v ≠ 0) (n : ℤ) :
    lineX (ray v) n = (v 1).sign * (n - |v 0| * n / (|v 0| + |v 1|)) := by
  refine congrFun (primitive_eq (g := fun n => (v 1).sign * (n - |v 0| * n / (|v 0| + |v 1|)))
    (by simp) fun n => ?_) n
  have hN := period_pos hv
  have h2 := Int.emod_nonneg (|v 0| * n) hN.ne'
  have key : ∀ p : Prop, [Decidable p] → stepX (if p then 2 else 0) = 0 := fun p _ => by
    split_ifs <;> rfl
  rw [ray_step hv, ray]
  by_cases h : |v 0| * n % (|v 0| + |v 1|) < |v 1|
  · rw [if_pos h, if_pos h, add_zero, add_sub_right_comm, mul_add, mul_one]
    congr 1
    rcases lt_trichotomy (v 1) 0 with h0 | h0 | h0
    · rw [Int.sign_eq_neg_one_of_neg h0, if_neg h0.not_gt]
      rfl
    · have := abs_eq_zero.2 h0
      omega
    · rw [Int.sign_eq_one_of_pos h0, if_pos h0]
      rfl
  · rw [if_neg h, if_neg h, key, add_zero, add_sub_add_right_eq_sub]

/-- A straight line repeats a word of its class. -/
theorem isLine_ray (hv : v ≠ 0) : IsLine v (ray v) := by
  have hN := period_pos hv
  have h : |v 0| * (|v 0| + |v 1|) / (|v 0| + |v 1|) = |v 0| := Int.mul_ediv_cancel _ hN.ne'
  refine ⟨isReducedLine_ray v, _, hN, fun n => ?_, ?_, ?_⟩
  · rw [ray, ray, mul_add, Int.add_mul_emod_self_right]
  · rw [lineY_ray hv, h, Int.sign_mul_abs]
  · rw [lineX_ray hv, h, add_sub_cancel_left, Int.sign_mul_abs]

/-- The height has multiples in all residue classes. -/
theorem exists_mul_eq (hv : IsCoprime (v 0) (v 1)) (r : ℤ) :
    ∃ m s, |v 0| * m = r + (|v 0| + |v 1|) * s := by
  have h : IsCoprime |v 0| (|v 0| + |v 1|) := by
    simpa [add_comm] using (hv.abs_abs).add_mul_left_right 1
  obtain ⟨x, y, h⟩ := h
  exact ⟨r * x, -(r * y), by linear_combination r * h⟩

/-- The ray of the opposite direction is the ray read backwards. -/
theorem exists_ray_neg (hv : IsCoprime (v 0) (v 1)) :
    ∃ m, ∀ n, ray (-v) n = backwards (ray v) (n + m) := by
  have hN := period_pos (ne_zero_of_isCoprime hv)
  obtain ⟨m, s, h⟩ := exists_mul_eq hv (1 - |v 1|)
  refine ⟨m, fun n => ?_⟩
  have h1 := Int.emod_nonneg (|v 0| * n) hN.ne'
  have h2 := Int.emod_lt_of_pos (|v 0| * n) hN
  have h3 := Int.mul_ediv_add_emod (|v 0| * n) (|v 0| + |v 1|)
  have h0 := abs_nonneg (v 0)
  have h0' := abs_nonneg (v 1)
  rw [backwards, ray, ray, Pi.neg_apply, Pi.neg_apply, abs_neg, abs_neg]
  by_cases h5 : |v 0| * n % (|v 0| + |v 1|) < |v 1|
  · have h4 := ((Int.ediv_emod_unique hN (a := |v 0| * -(n + m))
      (r := |v 1| - 1 - |v 0| * n % (|v 0| + |v 1|))
      (q := -(|v 0| * n / (|v 0| + |v 1|)) - s)).2 ⟨by linarith, by omega, by omega⟩).2
    have h6 : v 1 ≠ 0 := fun h => by
      have := abs_eq_zero.2 h
      omega
    have h7 : |v 0| * -(n + m) % (|v 0| + |v 1|) < |v 1| := by omega
    rw [if_pos h5, if_pos h7]
    rcases h6.lt_or_gt with h6 | h6
    · rw [if_pos (by omega), if_neg (by omega)]
      rfl
    · rw [if_neg (by omega), if_pos (by omega)]
      rfl
  · have h4 := ((Int.ediv_emod_unique hN (a := |v 0| * -(n + m))
      (r := |v 1| - 1 - |v 0| * n % (|v 0| + |v 1|) + (|v 0| + |v 1|))
      (q := -(|v 0| * n / (|v 0| + |v 1|)) - s - 1)).2 ⟨by linarith, by omega, by omega⟩).2
    have h6 : v 0 ≠ 0 := fun h => by
      have := abs_eq_zero.2 h
      omega
    have h7 : ¬ |v 0| * -(n + m) % (|v 0| + |v 1|) < |v 1| := by omega
    rw [if_neg h5, if_neg h7]
    rcases h6.lt_or_gt with h6 | h6
    · rw [if_pos (by omega), if_neg (by omega)]
      rfl
    · rw [if_neg (by omega), if_pos (by omega)]
      rfl

/-- Passages over the ray of the opposite direction. -/
theorem passes_ray_neg (hv : IsCoprime (v 0) (v 1)) (hσ : σ = 1 ∨ σ = -1) :
    Passes σ a (ray (-v)) ↔ Passes (-σ) a (ray v) := by
  obtain ⟨m, hm⟩ := exists_ray_neg hv
  rw [passes_symm hσ, funext hm, passes_shift, ← passes_symm hσ, passes_backwards]

/-- Straight lines pass as their ray. -/
theorem IsStraight.passes_iff (h : IsStraight v a) : Passes σ a b ↔ Passes σ (ray v) b := by
  obtain ⟨-, m, hm⟩ := h
  rw [funext hm, passes_shift]

/-- The squares of a line with another starting point. -/
theorem primitive_shift (f : ℤ → ℤ) (m n : ℤ) :
    primitive (fun n => f (n + m)) n = primitive f (n + m) - primitive f m := by
  refine congrFun (primitive_eq (g := fun n => primitive f (n + m) - primitive f m) (by simp)
    fun n => ?_) n
  rw [add_right_comm, primitive_add_one]
  ring

/-- A word on a straight line goes round its period several times. -/
theorem IsStraight.exists_eq_smul {d : Fin 2 → ℤ} (h : IsStraight v a) (ha : IsLine d a) :
    ∃ k : ℤ, 0 < k ∧ d = k • v := by
  obtain ⟨hv, m, hm⟩ := h
  obtain ⟨-, N, hN, ha, h0, h1⟩ := ha
  obtain ⟨-, M, hM, hr, h0', h1'⟩ := isLine_ray (ne_zero_of_isCoprime hv)
  have haM : Function.Periodic a M := fun n => by rw [hm, hm, add_right_comm, hr]
  have e0 : lineY a M = v 0 := by
    have := primitive_shift (fun n => stepY (ray v n)) m M
    rw [lineY, funext hm, this, add_comm M, ← h0']
    have := lineY_add_mul_period hr m 1
    rw [one_mul, one_mul] at this
    exact sub_eq_of_eq_add' this
  have e1 : lineX a M = v 1 := by
    have := primitive_shift (fun n => stepX (ray v n)) m M
    rw [lineX, funext hm, this, add_comm M, ← h1']
    have := lineX_add_mul_period hr m 1
    rw [one_mul, one_mul] at this
    exact sub_eq_of_eq_add' this
  -- the classes over a common period
  have f0 : N * v 0 = M * d 0 := by
    have h2 := lineY_add_mul_period ha 0 M
    have h3 := lineY_add_mul_period haM 0 N
    rw [mul_comm, h2, h0, e0] at h3
    linarith
  have f1 : N * v 1 = M * d 1 := by
    have h2 := lineX_add_mul_period ha 0 M
    have h3 := lineX_add_mul_period haM 0 N
    rw [mul_comm, h2, h1, e1] at h3
    linarith
  obtain ⟨x, y, hxy⟩ := hv
  have hNM : N = M * (x * d 0 + y * d 1) := by linear_combination x * f0 + y * f1 - N * hxy
  refine ⟨x * d 0 + y * d 1, (pos_iff_pos_of_mul_pos (by rwa [← hNM])).1 hM, ?_⟩
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  refine mul_left_cancel₀ hM.ne' ?_
  rw [← mul_assoc, ← hNM]
  fin_cases i
  · exact f0.symm
  · exact f1.symm

end ray

end FurtherProofs.GraphManifold.Words
