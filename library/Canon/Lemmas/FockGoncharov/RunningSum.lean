import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Running sums along the cycle of a permutation

An integer is attached to each point of a finite set, and a walk goes round a cycle `F` of a
permutation, adding at each step the integer of the point reached. If `c d ≤ j < 0` and the
walk from the height `j` at `d` stays negative for ever, the pair `(d, j)` is said to escape.
The number of these pairs is the negative part of the sum of the integers over the cycle. Fock
and Goncharov use this count for the curves of a lamination that spiral into a hole.

## Main result

* `FockGoncharov.card_escape`: the count of the escaping pairs.
-/

namespace FockGoncharov

variable {D : Type*}

/-- The sum of the values of `c` at the `t` points after `d` along the permutation `σ`. -/
def runningSum (σ : Equiv.Perm D) (c : D → ℤ) (d : D) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t, c (σ^[i + 1] d)

variable (σ : Equiv.Perm D) (c : D → ℤ)

/-- The sum over no steps is zero. -/
theorem runningSum_zero (d : D) : runningSum σ c d 0 = 0 :=
  Finset.sum_range_zero _

/-- One more step at the end adds the value at the point reached. -/
theorem runningSum_succ (d : D) (t : ℕ) :
    runningSum σ c d (t + 1) = runningSum σ c d t + c (σ^[t + 1] d) :=
  Finset.sum_range_succ _ _

/-- One more step at the beginning adds the value at the next point. -/
theorem runningSum_succ' (d : D) (t : ℕ) :
    runningSum σ c d (t + 1) = c (σ d) + runningSum σ c (σ d) t := by
  unfold runningSum
  rw [Finset.sum_range_succ', add_comm]
  congr 1

/-- The running sum of a sum of steps. -/
theorem runningSum_add (d : D) (s t : ℕ) :
    runningSum σ c d (s + t) = runningSum σ c d s + runningSum σ c (σ^[s] d) t := by
  induction t with
  | zero => simp [runningSum]
  | succ t ih =>
    rw [← Nat.add_assoc, runningSum_succ, ih, runningSum_succ, ← Function.iterate_add_apply]
    rw [show t + 1 + s = s + t + 1 by omega]
    ring

variable [Fintype D] [DecidableEq D]

/-- **The escaping pairs of a cycle are as many as the negative part of its sum.** -/
theorem card_escape (F : Finset D) (hF : ∀ d, σ d ∈ F ↔ d ∈ F)
    (hconn : ∀ d ∈ F, ∀ d' ∈ F, σ.SameCycle d d') (W : Finset (D × ℤ))
    (hW : ∀ x, x ∈ W ↔
      x.1 ∈ F ∧ c x.1 ≤ x.2 ∧ x.2 < 0 ∧ ∀ t, x.2 + runningSum σ c x.1 t < 0) :
    (W.card : ℤ) = max 0 (-∑ d ∈ F, c d) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · have : W = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using ((hW x).1 hx).1
    simp [this]
  set N := orderOf σ with hN
  have hN0 : 0 < N := orderOf_pos σ
  have hper : ∀ d, σ^[N] d = d := fun d => by
    rw [Equiv.Perm.iterate_eq_pow, hN, pow_orderOf_eq_one]
    rfl
  have hshift : ∀ g : D → ℤ, ∑ d ∈ F, g (σ d) = ∑ d ∈ F, g d := fun g =>
    Finset.sum_equiv σ (fun d => (hF d).symm) fun d _ => rfl
  have hshift' : ∀ (k : ℕ) (g : D → ℤ), ∑ d ∈ F, g (σ^[k] d) = ∑ d ∈ F, g d := by
    intro k
    induction k with
    | zero => exact fun g => rfl
    | succ k ih =>
      intro g
      simp only [Function.iterate_succ_apply']
      rw [ih fun d => g (σ d), hshift]
  have hstep : ∀ d, runningSum σ c (σ d) N = runningSum σ c d N := by
    intro d
    have h1 := runningSum_succ' σ c d N
    rw [runningSum_succ, Function.iterate_succ_apply, hper] at h1
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = runningSum σ c d₀ N := ⟨_, rfl⟩
  have hconst : ∀ d ∈ F, runningSum σ c d N = S := by
    intro d hd
    obtain ⟨k, hk⟩ := (hconn d₀ hd₀ d hd).exists_nat_pow_eq
    rw [← hk, hS, ← Equiv.Perm.iterate_eq_pow]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
  have htotal : (F.card : ℤ) * S = N * ∑ d ∈ F, c d := by
    have h1 : ∑ d ∈ F, runningSum σ c d N = (N : ℤ) * ∑ d ∈ F, c d := by
      unfold runningSum
      rw [Finset.sum_comm]
      simp only [hshift' _ c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← h1, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℤ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨d₀, hd₀⟩
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN0
  rcases lt_or_ge 0 (∑ d ∈ F, c d) with hH | hH
  · have hSpos : 0 < S := by
      by_contra h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hcard.le (not_lt.1 h), mul_pos hNz hH]
    have hempty : W = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨hxF, -, hx0, hall⟩ := (hW x).1 hx
      have hmul : ∀ k : ℕ, runningSum σ c x.1 (N * k) = k * S := by
        intro k
        induction k with
        | zero => simp [runningSum]
        | succ k ih =>
          rw [Nat.mul_succ, Nat.add_comm, runningSum_add, hper, ih, hconst _ hxF]
          push_cast
          ring
      have h1 := hall (N * x.2.natAbs)
      rw [hmul] at h1
      have h2 : (x.2.natAbs : ℤ) = -x.2 := by omega
      rw [h2] at h1
      nlinarith
    rw [hempty, max_eq_left (neg_nonpos.2 hH.le)]
    rfl
  have hSle : S ≤ 0 := by
    by_contra h
    nlinarith [mul_pos hcard (not_le.1 h), mul_nonpos_of_nonneg_of_nonpos hNz.le hH]
  let M : D → ℤ := fun d =>
    (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (runningSum σ c d)
  have hMle : ∀ d ∈ F, ∀ t, runningSum σ c d t ≤ M d := by
    intro d hd t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.lt_or_ge t (N + 1) with ht | ht
      · exact Finset.le_sup' (runningSum σ c d) (Finset.mem_range.2 ht)
      · have h1 : runningSum σ c d t = S + runningSum σ c d (t - N) := by
          rw [← hconst d hd]
          conv_lhs => rw [show t = N + (t - N) by omega]
          rw [runningSum_add, hper]
        have h2 := ih (t - N) (by omega)
        omega
  have hMex : ∀ d, ∃ t, M d = runningSum σ c d t := fun d => by
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (N + 1))
      Finset.nonempty_range_add_one (runningSum σ c d)
    exact ⟨t, ht⟩
  have hM0 : ∀ d ∈ F, 0 ≤ M d := fun d hd =>
    (runningSum_zero σ c d).ge.trans (hMle d hd 0)
  have hrec : ∀ d ∈ F, M d = max 0 (c (σ d) + M (σ d)) := by
    intro d hd
    apply le_antisymm
    · obtain ⟨t, ht⟩ := hMex d
      rcases t with - | t
      · rw [ht]
        exact le_max_of_le_left (runningSum_zero σ c d).le
      · rw [ht, runningSum_succ']
        exact le_max_of_le_right (by linarith [hMle (σ d) ((hF d).2 hd) t])
    · refine max_le (hM0 d hd) ?_
      obtain ⟨t, ht⟩ := hMex (σ d)
      rw [ht, ← runningSum_succ']
      exact hMle d hd (t + 1)
  have hWeq : W = F.biUnion fun d => (Finset.Ico (c d) (-M d)).image (Prod.mk d) := by
    ext ⟨d, j⟩
    simp only [hW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨hd, hc, -, hall⟩
      obtain ⟨t, ht⟩ := hMex d
      have := hall t
      exact ⟨d, hd, j, ⟨hc, by omega⟩, rfl, rfl⟩
    · rintro ⟨d', hd, j', ⟨hc, hj⟩, rfl, rfl⟩
      have h0 := hM0 d' hd
      refine ⟨hd, hc, by omega, fun t => ?_⟩
      have := hMle d' hd t
      omega
  rw [hWeq, Finset.card_biUnion]
  · rw [Nat.cast_sum, max_eq_right (neg_nonneg.2 hH)]
    have hterm : ∀ d ∈ F,
        ((((Finset.Ico (c d) (-M d)).image (Prod.mk d)).card : ℕ) : ℤ) =
          M (σ⁻¹ d) - (c d + M d) := by
      intro d hd
      have h1 : σ⁻¹ d ∈ F := by
        rw [← hF]
        simpa using hd
      have h2 := hrec _ h1
      rw [show σ (σ⁻¹ d) = d from σ.apply_symm_apply d] at h2
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective d), Int.card_Ico,
        Int.toNat_eq_max, h2]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← hshift fun d => M (σ⁻¹ d)]
    simp
  · intro d _ d' _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨j, -, rfl⟩ ⟨j', -, h⟩
    exact hne (congrArg Prod.fst h).symm

end FockGoncharov
