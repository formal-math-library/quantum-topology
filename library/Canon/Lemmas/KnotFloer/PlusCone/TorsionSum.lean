/-
The torsion sums of a knot complex over the labels of all classes of one coefficient.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ChainCounts
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeDelta

/-!
# Torsion sums over the labels of a surgery

Fold `Tₛ` to `Tₛ + s` for negative `s`; for a knot complex of Euler characteristic one with
`∑ (-1) ^ M x * A x = 0` it then vanishes for large `|s|`, and twice its sum over all `s` is
`∑ (-1) ^ M x * A x ^ 2`, the number `Δ''(1)`.  The labels `⌊(i + P n) / q⌋` of the classes
`0 ≤ i < P` take every value `q` times, so the sums of the folded numbers over the windows of all
classes add up to `q` times that.

## Main definitions

* `KnotFloer.PlusCone.foldedTorsion C s`: the folded number.

## Main results

* `KnotFloer.PlusCone.sum_torsionSum_sub_shift`, `sum_torsionSum_add_shift`: the two forms in
  the reduced Euler characteristics.
* `KnotFloer.PlusCone.two_mul_sum_foldedTorsion`: the total.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

variable {G : Type*} (C : KnotComplex G)

/-- The moment `∑ x, (-1) ^ M x * A x ^ j` of the gradings of a knot complex. -/
def eulerMoment (j : ℕ) : ℤ :=
  ∑ᶠ x, ((C.maslov x).negOnePow : ℤ) * C.alexander x ^ j

/-- The torsion sum `Tₛ`, increased by `s` for negative `s`. -/
def foldedTorsion (s : ℤ) : ℤ :=
  torsionSum C s + if s < 0 then s else 0

variable {C} {s : ℤ → ℤ} {σ : ℤ → ℤ} {M N : ℤ}

/-- A half shift is minus the sum of the labels from it to zero. -/
theorem sum_label_eq_neg (hσ : ∀ n, σ (n + 1) = σ n + s n) (h0 : σ 0 = 0) (hM : M ≤ 0) :
    ∑ n ∈ Finset.Ico M 0, s n = -σ M := by
  induction M, hM using Int.leInductionDown with
  | base => simp [h0]
  | pred k hk ih =>
    rw [show Finset.Ico (k - 1) 0 = insert (k - 1) (Finset.Ico k 0) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), ih]
    have := hσ (k - 1)
    rw [sub_add_cancel] at this
    omega

/-- The folded sum over a window. -/
theorem sum_foldedTorsion (hN : 0 ≤ N) (hs : ∀ n, s n < 0 ↔ n < 0) :
    ∑ n ∈ Finset.Ico M N, foldedTorsion C (s n) =
      ∑ n ∈ Finset.Ico M N, torsionSum C (s n) + ∑ n ∈ Finset.Ico M 0, s n := by
  simp only [foldedTorsion, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, hs]
  omega

/-- The form for increasing labels. -/
theorem sum_torsionSum_sub_shift (hσ : ∀ n, σ (n + 1) = σ n + s n) (h0 : σ 0 = 0) (hM : M ≤ 0)
    (hN : 0 ≤ N) (hs : ∀ n, s n < 0 ↔ n < 0) :
    -σ M + ∑ n ∈ Finset.Ico M N, torsionSum C (s n) =
      ∑ n ∈ Finset.Ico M N, foldedTorsion C (s n) := by
  rw [sum_foldedTorsion hN hs, sum_label_eq_neg hσ h0 hM]
  ring

/-- The form for decreasing labels, with the half shifts of the reversed labels. -/
theorem sum_torsionSum_add_shift (hσ : ∀ n, σ (n - 1) = σ n + s n) (h0 : σ 0 = 0) (hM : M ≤ 0)
    (hN : 0 ≤ N) (hs : ∀ n, s n < 0 ↔ n < 0) :
    σ (M - 1) + ∑ n ∈ Finset.Ico M N, torsionSum C (s n) =
      s 0 + ∑ n ∈ Finset.Ico M N, foldedTorsion C (s n) := by
  have h := sum_label_eq_neg (σ := fun n => s 0 - σ (n - 1)) (s := s) (M := M) (fun n => by
    have := hσ n
    rw [show n + 1 - 1 = n by ring]
    omega) (by have := hσ 0; omega) hM
  rw [sum_foldedTorsion hN hs, h]
  ring

/-- The folded kernel over one level `a`: `max 0 (a - s)`, plus `s - a` for negative `s`. -/
def foldedLevel (a s : ℤ) : ℤ :=
  max 0 (a - s) + if s < 0 then s - a else 0

/-- The folded numbers of a complex of Euler characteristic one and first moment zero. -/
theorem foldedTorsion_eq [Fintype G] (h0 : eulerMoment C 0 = 1) (h1 : eulerMoment C 1 = 0)
    (s : ℤ) :
    foldedTorsion C s = ∑ x, ((C.maslov x).negOnePow : ℤ) * foldedLevel (C.alexander x) s := by
  simp only [eulerMoment, finsum_eq_sum_of_fintype, pow_zero, pow_one, mul_one] at h0 h1
  rw [foldedTorsion, torsionSum, finsum_eq_sum_of_fintype]
  simp only [foldedLevel, mul_add, Finset.sum_add_distrib]
  congr 1
  split_ifs
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h0, h1]
    ring
  · simp

/-- The folded levels far from zero vanish. -/
theorem foldedLevel_eq_zero {a s : ℤ} (h : |a| ≤ s ∨ s < -|a|) : foldedLevel a s = 0 := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  rw [foldedLevel]
  split_ifs <;> omega

/-- Twice the sum of the folded levels is `a * (a + 1)`. -/
theorem two_mul_sum_foldedLevel {a B : ℤ} (hB : |a| < B) :
    2 * ∑ s ∈ Finset.Ico (-B) B, foldedLevel a s = a * (a + 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hB
  rcases le_or_gt 0 a with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, by omega⟩
    clear h h1 hB
    induction n with
    | zero =>
      rw [Finset.sum_eq_zero fun s _ => ?_]
      · simp
      · rw [foldedLevel]
        split_ifs <;> omega
    | succ n ih =>
      have e : ∀ s : ℤ, foldedLevel (n + 1 : ℕ) s =
          foldedLevel n s + if 0 ≤ s ∧ s ≤ n then 1 else 0 := fun s => by
        simp only [foldedLevel, Nat.cast_succ]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, mul_add, ih (by omega),
        ← Finset.sum_filter, show (Finset.Ico (-B) B).filter (fun s => 0 ≤ s ∧ s ≤ (n : ℤ)) =
          Finset.Icc 0 (n : ℤ) by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega]
      simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = -(n : ℤ) := ⟨(-a).toNat, by omega⟩
    clear h h2 hB
    induction n with
    | zero =>
      rw [Finset.sum_eq_zero fun s _ => ?_]
      · simp
      · rw [foldedLevel]
        split_ifs <;> omega
    | succ n ih =>
      have e : ∀ s : ℤ, foldedLevel (-((n + 1 : ℕ) : ℤ)) s =
          foldedLevel (-(n : ℤ)) s + if -(n : ℤ) ≤ s ∧ s ≤ -1 then 1 else 0 := fun s => by
        simp only [foldedLevel, Nat.cast_succ]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, mul_add, ih (by omega),
        ← Finset.sum_filter, show (Finset.Ico (-B) B).filter (fun s => -(n : ℤ) ≤ s ∧ s ≤ -1) =
          Finset.Icc (-(n : ℤ)) (-1) by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega]
      simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring

/-- The classes `0 ≤ i < P` share out the integers of an interval. -/
theorem sum_fin_classes (g : ℤ → ℤ) (P : ℕ) {M N : ℤ} (h : M ≤ N) :
    ∑ i : Fin P, ∑ n ∈ Finset.Ico M N, g ((i : ℤ) + P * n) =
      ∑ m ∈ Finset.Ico (P * M) (P * N), g m := by
  induction N, h using Int.leInduction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_congr rfl fun i _ => by
      rw [show Finset.Ico M (N + 1) = insert N (Finset.Ico M N) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega, Finset.sum_insert (by simp)]]
    rw [Finset.sum_add_distrib, ih, add_comm]
    have hP : (0 : ℤ) ≤ P := by positivity
    rw [← Finset.Ico_union_Ico_eq_Ico
      (show (P : ℤ) * M ≤ P * N from mul_le_mul_of_nonneg_left hMN hP)
      (show (P : ℤ) * N ≤ P * (N + 1) from mul_le_mul_of_nonneg_left (by omega) hP),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    congr 1
    rw [mul_add, mul_one, Int.Ico_eq_finset_map, Finset.sum_map, add_sub_cancel_left,
      Int.toNat_natCast, Fin.sum_univ_eq_sum_range (fun i => g ((i : ℤ) + P * N))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_comm]

/-- An integer interval of quotients by `q` takes each of its values `q` times. -/
theorem sum_ediv (g : ℤ → ℤ) {q : ℤ} (hq : 0 < q) {A B : ℤ} (h : A ≤ B) :
    ∑ m ∈ Finset.Ico (q * A) (q * B), g (m / q) = q * ∑ s ∈ Finset.Ico A B, g s := by
  obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q = Q := ⟨q.toNat, by omega⟩
  rw [← sum_fin_classes (fun m => g (m / Q)) Q h]
  have he : ∀ (i : Fin Q) (s : ℤ), ((i : ℤ) + Q * s) / Q = s := fun i s => by
    rw [Int.add_mul_ediv_left _ _ hq.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.isLt), zero_add]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable (C) in
/-- The windows `[-q B, q B)` serve for the labels of all classes. -/
theorem exists_common_window : ∃ B₀ : ℤ, 1 ≤ B₀ ∧ (∀ x, |C.alexander x| < B₀) ∧
    ∀ B ≥ B₀, ∀ (P q : ℕ), 1 ≤ P → 1 ≤ q → ∀ (i : Fin P) (step : ℤ), |step| ≤ 1 →
      SurgeryFormula.IsWindow C (fun n => ((i : ℤ) + P * n) / q) step (-(q * B)) (q * B) := by
  have := C.finite_generator
  obtain ⟨B, hB⟩ := (Set.finite_range fun x => |C.alexander x| + 1).bddAbove
  refine ⟨max B 1, le_max_right _ _, fun x => by
    have h : |C.alexander x| + 1 ≤ B := hB ⟨x, rfl⟩
    omega, fun B' hB' P q hP hq i step hstep => ?_⟩
  obtain ⟨hs1, hs2⟩ := abs_le.1 hstep
  have hq0 : (0 : ℤ) < q := by omega
  have hqB : 1 ≤ (q : ℤ) * B' := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hP1 : (1 : ℤ) ≤ P := by omega
  have hi : ((i : ℕ) : ℤ) < P := by exact_mod_cast i.isLt
  refine ⟨by omega, by omega, fun n hn => ?_, fun n hn => ?_⟩
  · have h : B' ≤ ((i : ℤ) + P * n) / q := (Int.le_ediv_iff_mul_le hq0).2 (by
      nlinarith [mul_le_mul_of_nonneg_right hP1 (show 0 ≤ n by omega)])
    refine ⟨fun x => ?_, show 1 ≤ ((i : ℤ) + P * n) / q by omega⟩
    have h1 : |C.alexander x| + 1 ≤ B := hB ⟨x, rfl⟩
    have h2 := le_abs_self (C.alexander x)
    show C.alexander x ≤ ((i : ℤ) + P * n) / q
    omega
  · have h : ((i : ℤ) + P * n) / q ≤ -B' := Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hq0).2 (by
      nlinarith [mul_le_mul_of_nonpos_right hP1 (show n + 1 ≤ 0 by omega)]))
    refine ⟨fun x => ?_, show ((i : ℤ) + P * n) / q ≤ -1 by omega⟩
    have h1 : |C.alexander x| + 1 ≤ B := hB ⟨x, rfl⟩
    have h2 := neg_abs_le (C.alexander x)
    show ((i : ℤ) + P * n) / q ≤ C.alexander x
    omega

/-- **The total over all classes.**  Twice the folded sums over the windows of the classes
`0 ≤ i < P` add up to `q` times the second moment. -/
theorem two_mul_sum_foldedTorsion (h0 : eulerMoment C 0 = 1) (h1 : eulerMoment C 1 = 0)
    {B : ℤ} (hB : ∀ x, |C.alexander x| < B) (hB1 : 1 ≤ B) {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) :
    2 * ∑ i : Fin P, ∑ n ∈ Finset.Ico (-(q * B)) (q * B),
        foldedTorsion C (((i : ℤ) + P * n) / q) = q * eulerMoment C 2 := by
  classical
  have := C.finite_generator
  let := Fintype.ofFinite G
  have hqB : 1 ≤ (q : ℤ) * B := one_le_mul_of_one_le_of_one_le (by omega) hB1
  have hPle : (q : ℤ) * B ≤ P * (q * B) := le_mul_of_one_le_left (by omega) (by omega)
  rw [sum_fin_classes (fun m => foldedTorsion C (m / q)) P (by omega),
    ← Finset.sum_subset (s₁ := Finset.Ico ((q : ℤ) * -B) (q * B))
      (fun m hm => by simp only [Finset.mem_Ico, mul_neg] at hm ⊢; omega) fun m hm hm' => ?_,
    sum_ediv _ (by omega) (by omega)]
  · rw [eulerMoment, finsum_eq_sum_of_fintype, ← mul_assoc, mul_comm (2 : ℤ), mul_assoc]
    congr 1
    simp only [foldedTorsion_eq h0 h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [← Finset.mul_sum, mul_left_comm (2 : ℤ), two_mul_sum_foldedLevel (hB _)]
    rw [eulerMoment, finsum_eq_sum_of_fintype] at h1
    simp only [mul_add, mul_one, Finset.sum_add_distrib, ← sq]
    simp only [pow_one] at h1
    rw [h1, add_zero]
  · rw [foldedTorsion_eq h0 h1]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [foldedLevel_eq_zero, mul_zero]
    have := hB x
    simp only [Finset.mem_Ico, mul_neg, not_and_or, not_le, not_lt] at hm'
    rcases hm' with h | h
    · refine Or.inr (lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul (by omega)).2 ?_)
        (show -B + 1 ≤ -|C.alexander x| by omega) |>.trans_le le_rfl)
      nlinarith
    · refine Or.inl (le_trans (show |C.alexander x| ≤ B by omega) ?_)
      rw [Int.le_ediv_iff_mul_le (by omega)]
      linarith

end KnotFloer.PlusCone
