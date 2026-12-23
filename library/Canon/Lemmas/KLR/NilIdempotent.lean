import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.List.Range
import Canon.KLR.NilIdempotent
import Canon.Lemmas.KLR.Basic

/-!
# Lemmas on the idempotent `e_{i,m}`

The first part proves, for elements `X a`, `T a` of any semiring that satisfy the relations of
the nilHecke ring, that `X 0 ^ (m - 1) ⋯ X (m - 2) * T_{w₀}` is an idempotent. The second part
applies this to `KLRAlgebra.nilIdem` and computes its degree.
-/

section PartLongestWord

/-!
## The idempotent of the longest word for nilHecke relations

Let `X 0, X 1, …` and `T 0, T 1, …` be elements of a semiring that satisfy the relations of the
nilHecke ring on `n` strands (`KLRAlgebra.IsNilHecke`). This file proves, from the relations
alone, that the element

`X 0 ^ (m - 1) * X 1 ^ (m - 2) * ⋯ * X (m - 2)` times `T_{w₀}`,

where `T_{w₀} = (T 0) (T 1 T 0) (T 2 T 1 T 0) ⋯ (T (m - 2) ⋯ T 0)` is the product along a reduced
word of the longest permutation of `m ≤ n` strands, is an idempotent
(`KLRAlgebra.IsNilHecke.stair_mul_long_mul_self`).
-/

namespace KLRAlgebra

variable {A : Type*} [Semiring A]

/-- `nilCyc T j = T (j - 1) * ⋯ * T 1 * T 0`. -/
def nilCyc (T : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => T j * nilCyc T j

/-- `nilLong T m = (T 0) (T 1 T 0) ⋯ (T (m - 2) ⋯ T 0)`: the product of the `nilCyc T j` for
`j < m`, in increasing order. -/
def nilLong (T : ℕ → A) : ℕ → A
  | 0 => 1
  | m + 1 => nilLong T m * nilCyc T m

/-- `nilDots X j = X 0 * X 1 * ⋯ * X (j - 1)`. -/
def nilDots (X : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => nilDots X j * X j

/-- `nilStair X m` is the product of the `nilDots X j` for `j < m`, in decreasing order; for
commuting `X a` it is `X 0 ^ (m - 1) * X 1 ^ (m - 2) * ⋯ * X (m - 2)`. -/
def nilStair (X : ℕ → A) : ℕ → A
  | 0 => 1
  | m + 1 => nilDots X m * nilStair X m

@[simp] theorem nilCyc_zero (T : ℕ → A) : nilCyc T 0 = 1 := rfl

theorem nilCyc_succ (T : ℕ → A) (j : ℕ) : nilCyc T (j + 1) = T j * nilCyc T j := by
  rw [nilCyc]

@[simp] theorem nilLong_zero (T : ℕ → A) : nilLong T 0 = 1 := rfl

theorem nilLong_succ (T : ℕ → A) (m : ℕ) : nilLong T (m + 1) = nilLong T m * nilCyc T m := by
  rw [nilLong]

@[simp] theorem nilDots_zero (X : ℕ → A) : nilDots X 0 = 1 := rfl

theorem nilDots_succ (X : ℕ → A) (j : ℕ) : nilDots X (j + 1) = nilDots X j * X j := rfl

@[simp] theorem nilStair_zero (X : ℕ → A) : nilStair X 0 = 1 := rfl

theorem nilStair_succ (X : ℕ → A) (m : ℕ) :
    nilStair X (m + 1) = nilDots X m * nilStair X m := rfl

theorem nilCyc_eq_prod (T : ℕ → A) (j : ℕ) :
    nilCyc T j = ((List.range j).map fun a => T (j - 1 - a)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [nilCyc_succ, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    congr 2
    refine List.map_congr_left fun a _ => ?_
    change T (j - 1 - a) = T (j + 1 - 1 - (a + 1))
    congr 1
    omega

theorem nilLong_eq_prod (T : ℕ → A) (m : ℕ) :
    nilLong T m = ((List.range m).map (nilCyc T)).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [nilLong_succ, ih, List.range_succ, List.map_append, List.prod_append]; simp

theorem prod_pow_succ_eq (X : ℕ → A) (N : ℕ) (hX : ∀ a b, a < N → b < N → X a * X b = X b * X a)
    (e : ℕ → ℕ) (j : ℕ) (hj : j ≤ N) :
    ((List.range j).map fun a => X a ^ (e a + 1)).prod =
      nilDots X j * ((List.range j).map fun a => X a ^ e a).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : Commute ((List.range j).map fun a => X a ^ e a).prod (X j) := by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact Commute.pow_left (hX a j (by have := List.mem_range.1 ha; omega) (by omega)) _
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih (by omega), nilDots_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [pow_succ', mul_assoc, ← mul_assoc _ (X j), hc.eq, mul_assoc, mul_assoc]

theorem nilStair_eq_prod (X : ℕ → A) (N : ℕ)
    (hX : ∀ a b, a < N → b < N → X a * X b = X b * X a) (n : ℕ) (hn : n ≤ N) :
    nilStair X n = ((List.range n).map fun a => X a ^ (n - 1 - a)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (List.range n).map (fun a => X a ^ (n + 1 - 1 - a)) =
        (List.range n).map fun a => X a ^ (n - 1 - a + 1) := by
      refine List.map_congr_left fun a ha => ?_
      have := List.mem_range.1 ha
      congr 1
      omega
    rw [nilStair_succ, ih (by omega), List.range_succ, List.map_append, List.prod_append, h1,
      prod_pow_succ_eq X N hX _ n (by omega)]
    simp

/-- The relations of the nilHecke ring on `n` strands for elements `X a` (`a < n`) and `T a`
(`a + 1 < n`) of a semiring. -/
structure IsNilHecke (X T : ℕ → A) (n : ℕ) : Prop where
  dot_comm : ∀ a b, a < n → b < n → X a * X b = X b * X a
  cross_sq : ∀ a, a + 1 < n → T a * T a = 0
  cross_comm : ∀ a b, a + 1 < b → b + 1 < n → T a * T b = T b * T a
  cross_dot : ∀ a b, a + 1 < n → b < n → b ≠ a → b ≠ a + 1 → T a * X b = X b * T a
  cross_dot_lo : ∀ a, a + 1 < n → T a * X a = X (a + 1) * T a + 1
  dot_cross_lo : ∀ a, a + 1 < n → X a * T a = T a * X (a + 1) + 1
  braid : ∀ a, a + 2 < n → T a * T (a + 1) * T a = T (a + 1) * T a * T (a + 1)

namespace IsNilHecke

variable {X T : ℕ → A} {n : ℕ} (h : IsNilHecke X T n)

include h

theorem cross_mul_nilCyc {j b : ℕ} (hj : j < b) (hb : b + 1 < n) :
    T b * nilCyc T j = nilCyc T j * T b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [nilCyc_succ, ← mul_assoc, ← h.cross_comm j b hj hb, mul_assoc, ih (by omega), mul_assoc]

theorem nilCyc_succ_mul_cross_zero {j : ℕ} (hj : j + 1 < n) : nilCyc T (j + 1) * T 0 = 0 := by
  induction j with
  | zero => rw [nilCyc_succ, nilCyc_zero, mul_one, h.cross_sq 0 hj]
  | succ j ih => rw [nilCyc_succ, mul_assoc, ih (by omega), mul_zero]

theorem nilCyc_mul_cross {j a : ℕ} (ha : a + 2 ≤ j) (hj : j < n) :
    nilCyc T j * T (a + 1) = T a * nilCyc T j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge (a + 1) j with h1 | h1
    · rw [nilCyc_succ, mul_assoc, ih (by omega) (by omega), ← mul_assoc,
        ← h.cross_comm a j h1 hj, mul_assoc]
    · obtain rfl : j = a + 1 := by omega
      rw [nilCyc_succ, nilCyc_succ, mul_assoc, mul_assoc, ← h.cross_mul_nilCyc (by omega) hj,
        ← mul_assoc, ← mul_assoc, ← h.braid a hj, mul_assoc, mul_assoc]

theorem nilLong_mul_cross {m a : ℕ} (ha : a + 1 < m) (hm : m ≤ n) : nilLong T m * T a = 0 := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [nilLong_succ, mul_assoc]
    rcases a with _ | a
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [h.nilCyc_succ_mul_cross_zero (by omega), mul_zero]
    · rw [h.nilCyc_mul_cross (by omega) (by omega), ← mul_assoc, ih (by omega) (by omega),
        zero_mul]

theorem cross_mul_pair {a : ℕ} (ha : a + 1 < n) :
    T a * (X a * X (a + 1)) = X a * X (a + 1) * T a := by
  rw [← mul_assoc, h.cross_dot_lo a ha, add_mul, one_mul, mul_assoc,
    ← mul_add_one (X (a + 1)), ← h.dot_cross_lo a ha, ← mul_assoc,
    h.dot_comm (a + 1) a ha (by omega)]

theorem cross_mul_nilDots_of_le {j a : ℕ} (hj : j ≤ a) (ha : a + 1 < n) :
    T a * nilDots X j = nilDots X j * T a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [nilDots_succ, ← mul_assoc, ih (by omega), mul_assoc,
      h.cross_dot a j ha (by omega) (by omega) (by omega), mul_assoc]

theorem cross_mul_nilDots {j a : ℕ} (ha : a + 2 ≤ j) (hj : j ≤ n) :
    T a * nilDots X j = nilDots X j * T a := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge (a + 1) j with h1 | h1
    · rw [nilDots_succ, ← mul_assoc, ih (by omega) (by omega), mul_assoc,
        h.cross_dot a j (by omega) (by omega) (by omega) (by omega), mul_assoc]
    · obtain rfl : j = a + 1 := by omega
      rw [nilDots_succ, nilDots_succ, mul_assoc, ← mul_assoc,
        h.cross_mul_nilDots_of_le (le_refl a) (by omega), mul_assoc,
        h.cross_mul_pair (by omega), mul_assoc, mul_assoc, mul_assoc]

theorem mul_nilDots_mul_nilCyc {j : ℕ} (hj : j < n) (L : A) (hL : ∀ a, a < j → L * T a = 0) :
    L * nilDots X j * nilCyc T j = L := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : L * (nilDots X j * X j) * (T j * nilCyc T j) =
        L * T j * nilDots X j * X (j + 1) * nilCyc T j + L * nilDots X j * nilCyc T j := by
      rw [mul_assoc L (T j), h.cross_mul_nilDots_of_le (le_refl j) hj]
      have h2 : L * (nilDots X j * X j) * (T j * nilCyc T j) =
          L * nilDots X j * (X j * T j) * nilCyc T j := by
        simp only [mul_assoc]
      rw [h2, h.dot_cross_lo j hj, mul_add, add_mul, mul_one]
      simp only [mul_assoc]
    rw [nilDots_succ, nilCyc_succ, h1, hL j (by omega), zero_mul, zero_mul, zero_mul, zero_add,
      ih (by omega) fun a ha => hL a (by omega)]

theorem mul_nilStair_mul_nilLong {m : ℕ} (hm : m ≤ n) (L : A)
    (hL : ∀ a, a + 1 < m → L * T a = 0) : L * nilStair X m * nilLong T m = L := by
  induction m generalizing L with
  | zero => simp
  | succ m ih =>
    have h1 : L * (nilDots X m * nilStair X m) * (nilLong T m * nilCyc T m) =
        L * nilDots X m * nilStair X m * nilLong T m * nilCyc T m := by
      simp only [mul_assoc]
    rw [nilStair_succ, nilLong_succ, h1, ih (by omega) (L * nilDots X m) fun a ha => by
      rw [mul_assoc, ← h.cross_mul_nilDots (by omega) (by omega), ← mul_assoc,
        hL a (by omega), zero_mul]]
    exact h.mul_nilDots_mul_nilCyc (by omega) L fun a ha => hL a (by omega)

/-- The element `X 0 ^ (m - 1) ⋯ X (m - 2) * T_{w₀}` is an idempotent. -/
theorem stair_mul_long_mul_self {m : ℕ} (hm : m ≤ n) :
    nilStair X m * nilLong T m * (nilStair X m * nilLong T m) = nilStair X m * nilLong T m := by
  have h1 := h.mul_nilStair_mul_nilLong hm (nilLong T m) fun a ha => h.nilLong_mul_cross ha hm
  rw [mul_assoc, ← mul_assoc (nilLong T m), h1]

end IsNilHecke

end KLRAlgebra

end PartLongestWord

section PartNilIdempotent

/-!
## Lemmas on the idempotent `e_{i,m}`

The generators `x_a`, `τ_a` of `R(ν)` satisfy the relations of the nilHecke ring when all
strands have the same colour; hence `KLRAlgebra.nilIdem Q i m` is an idempotent
(`KLRAlgebra.nilIdem_mul_self`). It has degree `0` and equals `1` for `m ≤ 1`.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section OneColour

variable {ν : Multiset I} (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y)

include h

theorem crossSum_sq_of_forall_eq (a : Fin (Multiset.card ν - 1)) :
    crossSum Q a * crossSum Q a = 0 := by
  obtain ⟨s⟩ := Seq.nonempty ν
  have := crossSum_sq_mul_idem_of_eq Q (a := a) (i := s) (h _ (s.mem _) _ (s.mem _))
  rwa [idem_eq_one_of_forall_eq Q h s, mul_one] at this

theorem crossSum_mul_dotSum_lo_of_forall_eq (a : Fin (Multiset.card ν - 1)) :
    crossSum Q a * dotSum Q (lo a) = dotSum Q (hi a) * crossSum Q a + 1 := by
  obtain ⟨s⟩ := Seq.nonempty ν
  have := crossSum_mul_dotSum_lo_of_eq Q (a := a) (i := s) (h _ (s.mem _) _ (s.mem _))
  rwa [idem_eq_one_of_forall_eq Q h s, mul_one, mul_one] at this

theorem dotSum_mul_crossSum_lo_of_forall_eq (a : Fin (Multiset.card ν - 1)) :
    dotSum Q (lo a) * crossSum Q a = crossSum Q a * dotSum Q (hi a) + 1 := by
  obtain ⟨s⟩ := Seq.nonempty ν
  have := crossSum_mul_dotSum_hi_of_eq Q (a := a) (i := s) (h _ (s.mem _) _ (s.mem _))
  rw [idem_eq_one_of_forall_eq Q h s, mul_one, mul_one] at this
  exact this.symm

theorem crossSum_braid_of_forall_eq {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1) :
    crossSum Q a * crossSum Q b * crossSum Q a = crossSum Q b * crossSum Q a * crossSum Q b := by
  obtain ⟨s⟩ := Seq.nonempty ν
  have := crossSum_braid Q s hab fun h' => h'.2 (h _ (s.mem _) _ (s.mem _))
  rwa [idem_eq_one_of_forall_eq Q h s, mul_one, mul_one] at this

end OneColour

variable (ν : Multiset I)

/-- The element `x_a` of `R(ν)` for a natural number `a` (zero if there is no `a`-th strand). -/
noncomputable def dotAt (a : ℕ) : KLRAlgebra Q ν :=
  if h : a < Multiset.card ν then dotSum Q ⟨a, h⟩ else 0

/-- The element `τ_a` of `R(ν)` for a natural number `a` (zero if there is no `a + 1`-st
strand). -/
noncomputable def crossAt (a : ℕ) : KLRAlgebra Q ν :=
  if h : a < Multiset.card ν - 1 then crossSum Q ⟨a, h⟩ else 0

variable {ν}

theorem dotAt_val (a : Fin (Multiset.card ν)) : dotAt Q ν a.1 = dotSum Q a := dif_pos a.2

theorem crossAt_val (a : Fin (Multiset.card ν - 1)) : crossAt Q ν a.1 = crossSum Q a :=
  dif_pos a.2

theorem dotAt_of_lt {a : ℕ} (h : a < Multiset.card ν) : dotAt Q ν a = dotSum Q ⟨a, h⟩ :=
  dif_pos h

theorem crossAt_of_lt {a : ℕ} (h : a < Multiset.card ν - 1) :
    crossAt Q ν a = crossSum Q ⟨a, h⟩ := dif_pos h

/-- If all strands have the same colour, the elements `x_a`, `τ_a` of `R(ν)` satisfy the
relations of the nilHecke ring. -/
theorem isNilHecke (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    IsNilHecke (dotAt Q ν) (crossAt Q ν) (Multiset.card ν) where
  dot_comm a b ha hb := by rw [dotAt_of_lt Q ha, dotAt_of_lt Q hb, dotSum_comm]
  cross_sq a ha := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1), crossSum_sq_of_forall_eq Q h]
  cross_comm a b hab hb := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1),
      crossAt_of_lt Q (by omega : b < Multiset.card ν - 1)]
    exact crossSum_comm_far Q hab
  cross_dot a b ha hb h1 h2 := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1), dotAt_of_lt Q hb]
    exact crossSum_mul_dotSum_far Q (fun h' => h1 (congrArg Fin.val h'))
      (fun h' => h2 (congrArg Fin.val h'))
  cross_dot_lo a ha := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1),
      dotAt_of_lt Q (by omega : a < Multiset.card ν), dotAt_of_lt Q ha]
    exact crossSum_mul_dotSum_lo_of_forall_eq Q h ⟨a, by omega⟩
  dot_cross_lo a ha := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1),
      dotAt_of_lt Q (by omega : a < Multiset.card ν), dotAt_of_lt Q ha]
    exact dotSum_mul_crossSum_lo_of_forall_eq Q h ⟨a, by omega⟩
  braid a ha := by
    rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1),
      crossAt_of_lt Q (by omega : a + 1 < Multiset.card ν - 1)]
    exact crossSum_braid_of_forall_eq Q h rfl

theorem stairDots_eq : stairDots Q ν = nilStair (dotAt Q ν) (Multiset.card ν) := by
  have h1 : (fun a : Fin (Multiset.card ν) => dotSum Q a ^ (Multiset.card ν - 1 - a.1)) =
      (fun a : ℕ => dotAt Q ν a ^ (Multiset.card ν - 1 - a)) ∘ Fin.val := by
    funext a
    simp only [Function.comp_apply, dotAt_val]
  rw [stairDots, nilStair_eq_prod (dotAt Q ν) (Multiset.card ν)
    (fun a b ha hb => by rw [dotAt_of_lt Q ha, dotAt_of_lt Q hb, dotSum_comm]) _ le_rfl,
    List.ofFn_eq_map, h1, ← List.map_map, List.map_coe_finRange_eq_range]

theorem longCross_eq : longCross Q ν = nilLong (crossAt Q ν) (Multiset.card ν) := by
  have h1 : (fun m : Fin (Multiset.card ν) =>
      (List.ofFn fun a : Fin m.1 =>
        crossSum Q ⟨m.1 - 1 - a.1, by have := a.2; have := m.2; omega⟩).prod) =
      nilCyc (crossAt Q ν) ∘ Fin.val := by
    funext m
    have h2 : (fun a : Fin m.1 =>
        crossSum Q ⟨m.1 - 1 - a.1, by have := a.2; have := m.2; omega⟩) =
        (fun a : ℕ => crossAt Q ν (m.1 - 1 - a)) ∘ Fin.val := by
      funext a
      have := a.2
      have := m.2
      simp only [Function.comp_apply]
      rw [crossAt_of_lt Q (by omega)]
    rw [Function.comp_apply, nilCyc_eq_prod, List.ofFn_eq_map, h2, ← List.map_map,
      List.map_coe_finRange_eq_range]
  rw [longCross, nilLong_eq_prod, List.ofFn_eq_map, h1, ← List.map_map,
    List.map_coe_finRange_eq_range]

/-- If all strands have the same colour, `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` is an idempotent of
`R(ν)`. -/
theorem stairDots_mul_longCross_mul_self (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    stairDots Q ν * longCross Q ν * (stairDots Q ν * longCross Q ν) =
      stairDots Q ν * longCross Q ν := by
  rw [stairDots_eq, longCross_eq]
  exact (isNilHecke Q h).stair_mul_long_mul_self le_rfl

/-- If all strands have the same colour, `τ_{w_0} τ_a = 0`: the word of `w_0` is the longest. -/
theorem longCross_mul_crossSum (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (a : Fin (Multiset.card ν - 1)) :
    longCross Q ν * crossSum Q a = 0 := by
  rw [longCross_eq, ← crossAt_val]
  exact (isNilHecke Q h).nilLong_mul_cross (by have := a.2; omega) le_rfl

theorem forall_eq_nsmul_singleton (i : I) (m : ℕ) :
    ∀ x ∈ m • ({i} : Multiset I), ∀ y ∈ m • ({i} : Multiset I), x = y := by
  intro x hx y hy
  rw [Multiset.nsmul_singleton] at hx hy
  rw [Multiset.eq_of_mem_replicate hx, Multiset.eq_of_mem_replicate hy]

/-- `e_{i,m}` is an idempotent. -/
theorem nilIdem_mul_self (i : I) (m : ℕ) : nilIdem Q i m * nilIdem Q i m = nilIdem Q i m :=
  stairDots_mul_longCross_mul_self Q (forall_eq_nsmul_singleton i m)

theorem card_nsmul_singleton (i : I) (m : ℕ) : Multiset.card (m • ({i} : Multiset I)) = m := by
  simp

theorem nilIdem_eq (i : I) (m : ℕ) :
    nilIdem Q i m = nilStair (dotAt Q (m • ({i} : Multiset I))) m *
      nilLong (crossAt Q (m • ({i} : Multiset I))) m := by
  rw [nilIdem, stairDots_eq, longCross_eq, card_nsmul_singleton]

/-- `e_{i,0} = 1`. -/
@[simp]
theorem nilIdem_zero (i : I) : nilIdem Q i 0 = 1 := by
  rw [nilIdem_eq]; simp

/-- `e_{i,1} = 1`. -/
@[simp]
theorem nilIdem_one (i : I) : nilIdem Q i 1 = 1 := by
  rw [nilIdem_eq]; simp [nilStair_succ, nilLong_succ]

section Grading

variable (c : I → I → ℤ)

theorem dotSum_mem_grading_of_forall_eq {i : I} (h : ∀ x ∈ ν, x = i)
    (a : Fin (Multiset.card ν)) : dotSum Q a ∈ grading c Q ν (c i i) := by
  refine Submodule.sum_mem _ fun s _ => ?_
  have := dot_mem_grading c Q ν a s
  rwa [h _ (s.mem a)] at this

theorem crossSum_mem_grading_of_forall_eq {i : I} (h : ∀ x ∈ ν, x = i)
    (a : Fin (Multiset.card ν - 1)) : crossSum Q a ∈ grading c Q ν (-c i i) := by
  refine Submodule.sum_mem _ fun s _ => ?_
  have := cross_mem_grading c Q ν a s
  rwa [h _ (s.mem _), h _ (s.mem _)] at this

theorem nilDots_mem_grading {X : ℕ → KLRAlgebra Q ν} {d : ℤ} (hX : ∀ a, X a ∈ grading c Q ν d)
    (j : ℕ) : nilDots X j ∈ grading c Q ν (j * d) := by
  induction j with
  | zero => simpa using one_mem_grading c Q ν
  | succ j ih =>
    have := mul_mem_grading c Q ν ih (hX j)
    rw [nilDots_succ]
    convert this using 2
    push_cast; ring

theorem nilCyc_mem_grading {T : ℕ → KLRAlgebra Q ν} {d : ℤ} (hT : ∀ a, T a ∈ grading c Q ν d)
    (j : ℕ) : nilCyc T j ∈ grading c Q ν (j * d) := by
  induction j with
  | zero => simpa using one_mem_grading c Q ν
  | succ j ih =>
    have := mul_mem_grading c Q ν (hT j) ih
    rw [nilCyc_succ]
    convert this using 2
    push_cast; ring

theorem nilStair_mem_grading {X : ℕ → KLRAlgebra Q ν} {d : ℤ}
    (hX : ∀ a, X a ∈ grading c Q ν d) (m : ℕ) :
    nilStair X m ∈ grading c Q ν ((∑ j ∈ range m, (j : ℤ)) * d) := by
  induction m with
  | zero => simpa using one_mem_grading c Q ν
  | succ m ih =>
    have := mul_mem_grading c Q ν (nilDots_mem_grading Q c hX m) ih
    rw [nilStair_succ]
    convert this using 2
    rw [Finset.sum_range_succ]; ring

theorem nilLong_mem_grading {T : ℕ → KLRAlgebra Q ν} {d : ℤ}
    (hT : ∀ a, T a ∈ grading c Q ν d) (m : ℕ) :
    nilLong T m ∈ grading c Q ν ((∑ j ∈ range m, (j : ℤ)) * d) := by
  induction m with
  | zero => simpa using one_mem_grading c Q ν
  | succ m ih =>
    have := mul_mem_grading c Q ν ih (nilCyc_mem_grading Q c hT m)
    rw [nilLong_succ]
    convert this using 2
    rw [Finset.sum_range_succ]; ring

/-- If all strands have the colour `i`, the element `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of `R(ν)` has
degree `0`. -/
theorem stairDots_mul_longCross_mem_grading {i : I} (h : ∀ x ∈ ν, x = i) :
    stairDots Q ν * longCross Q ν ∈ grading c Q ν 0 := by
  have hX : ∀ a, dotAt Q ν a ∈ grading c Q ν (c i i) := fun a => by
    unfold dotAt
    split_ifs with ha
    · exact dotSum_mem_grading_of_forall_eq Q c h _
    · exact Submodule.zero_mem _
  have hT : ∀ a, crossAt Q ν a ∈ grading c Q ν (-c i i) := fun a => by
    unfold crossAt
    split_ifs with ha
    · exact crossSum_mem_grading_of_forall_eq Q c h _
    · exact Submodule.zero_mem _
  have := mul_mem_grading c Q ν (nilStair_mem_grading Q c hX (Multiset.card ν))
    (nilLong_mem_grading Q c hT (Multiset.card ν))
  rw [stairDots_eq, longCross_eq]
  convert this using 2
  ring

/-- `e_{i,m}` has degree `0`. -/
theorem nilIdem_mem_grading (i : I) (m : ℕ) :
    nilIdem Q i m ∈ grading c Q (m • ({i} : Multiset I)) 0 :=
  stairDots_mul_longCross_mem_grading Q c fun x hx => by
    rw [Multiset.nsmul_singleton] at hx
    exact Multiset.eq_of_mem_replicate hx

end Grading

end KLRAlgebra

end PartNilIdempotent
