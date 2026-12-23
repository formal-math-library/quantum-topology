/-
The rank of the hat mapping cone of a rational surgery.
-/
import Canon.Lemmas.KnotFloer.HatCone.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The rank of the hat mapping cone

Spaces `V s` with functionals `v s`, `h s`, where `v s ≠ 0` exactly for `ν ≤ s` and `h s ≠ 0`
exactly for `s ≤ -ν`, and `V s` is a line for large `|s|`, give for the coefficient `p / q`,
`q > 0`, a cone of total dimension `p + 2 max 0 (e q - p) + q ∑ (dim V s - 1)`, where
`e = max (2 ν - 1) 0`. For `ν = 0` one asks also that `v 0 = h 0`, which is the case when the
mirror has `ν = 0` as well. So the first two terms are `p + 2 max 0 ((2 ν - 1) q - p)` for
`p > 0` and `|p| + 2 e q` for `p < 0`.

This is the proof of Proposition 9.6 of Ozsváth and Szabó on rational surgeries, with the surgery
formula as the hypothesis.  For `p > 0` the threshold `-μ` of `h` may differ from `-ν`: then
`2 ν - 1` becomes `ν + μ - 1`, so the dimension is monotone in `q` without any symmetry.

## Main results

* `KnotFloer.HatCone.finrank_coker_of_pos`, `KnotFloer.HatCone.finrank_coker_of_eq`
* `KnotFloer.HatCone.coneIndex_eq`
* `KnotFloer.HatCone.coneRank_of_pos`, `KnotFloer.HatCone.coneRank_eq`
-/

noncomputable section

open Module

namespace KnotFloer.HatCone

variable {k : Type*} [Field k] {V : ℤ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]
  {v h : ∀ s, V s →ₗ[k] k} {ν μ p q : ℤ}

/-- For `ν + μ > 0` the image is everything supported on the labels that one of the maps
reaches. -/
theorem range_coneMap_of_pos (hq : 0 < q) (hν : 0 < ν + μ) (hv : ∀ s, v s = 0 ↔ s < ν)
    (hh : ∀ s, h s = 0 ↔ -μ < s) :
    LinearMap.range (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
        (fun n => h (n / q))) =
      Finsupp.supported k k {m : ℤ | ν * q ≤ m ∨ m < (1 - μ) * q + p} := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [Finsupp.mem_supported']
    intro m hm
    simp only [Set.mem_ofPred_eq, not_or, not_le, not_lt] at hm
    have h1 : v (m / q) = 0 := (hv _).2 ((Int.ediv_lt_iff_lt_mul hq).2 hm.1)
    have h2 : h ((m - p) / q) = 0 := (hh _).2 (by
      have : 1 - μ ≤ (m - p) / q := (Int.le_ediv_iff_mul_le hq).2 (by linarith)
      omega)
    rw [coneMap_apply, h1, h2]
    simp
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨m, hm | hm, rfl⟩
    · have hs : ν ≤ m / q := (Int.le_ediv_iff_mul_le hq).2 hm
      obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := v (m / q))).2
        (mt (hv _).1 (by omega)) 1
      exact ⟨DFinsupp.single m x, by
        rw [coneMap_single, hx, (hh _).2 (by omega)]; simp⟩
    · have hs : (m - p) / q < 1 - μ := (Int.ediv_lt_iff_lt_mul hq).2 (by linarith)
      obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := h ((m - p) / q))).2
        (mt (hh _).1 (by omega)) 1
      exact ⟨DFinsupp.single (m - p) x, by
        rw [coneMap_single, hx, (hv _).2 (by omega), sub_add_cancel]; simp⟩

/-- The dimension of the quotient by a complement of the functions supported on a finite set. -/
theorem finrank_quotient_of_isCompl {R : Submodule k (ℤ →₀ k)} (J : Finset ℤ)
    (hc : IsCompl R (Finsupp.supported k k (J : Set ℤ))) : finrank k ((ℤ →₀ k) ⧸ R) = J.card := by
  rw [(Submodule.quotientEquivOfIsCompl _ _ hc).finrank_eq, finrank_supported]

/-- For `ν + μ > 0` the cokernel has dimension `max 0 ((ν + μ - 1) q - p)`. -/
theorem finrank_coker_of_pos (hq : 0 < q) (hν : 0 < ν + μ) (hv : ∀ s, v s = 0 ↔ s < ν)
    (hh : ∀ s, h s = 0 ↔ -μ < s) :
    (finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
      (fun n => v (n / q)) (fun n => h (n / q)))) : ℤ) = max 0 ((ν + μ - 1) * q - p) := by
  rw [range_coneMap_of_pos hq hν hv hh,
    finrank_quotient_of_isCompl (Finset.Ico ((1 - μ) * q + p) (ν * q)), Int.card_Ico]
  · rw [Int.toNat_eq_max, max_comm]; ring_nf
  · constructor
    · rw [Finsupp.disjoint_supported_supported_iff, Set.disjoint_left]
      intro m hm hJ
      simp only [Finset.coe_Ico, Set.mem_Ico] at hJ
      rcases hm with h' | h' <;> omega
    · rw [codisjoint_iff, ← Finsupp.supported_union, eq_top_iff]
      intro x _
      rw [Finsupp.mem_supported']
      intro m hm
      simp only [Finset.coe_Ico, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico] at hm
      omega

/-- For `p > 0` and `ν + μ ≤ 0` the map is onto. -/
theorem range_coneMap_eq_top (hq : 0 < q) (hp : 0 < p) (hν : ν + μ ≤ 0)
    (hv : ∀ s, v s = 0 ↔ s < ν) (hh : ∀ s, h s = 0 ↔ -μ < s) :
    LinearMap.range (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
        (fun n => h (n / q))) = ⊤ := by
  set D := coneMap (W := fun n => V (n / q)) p (fun n => v (n / q)) (fun n => h (n / q)) with hD
  have low : ∀ m, m / q < ν → Finsupp.single m (1 : k) ∈ LinearMap.range D := fun m hm => by
    have h1 : (m - p) / q ≤ m / q := Int.ediv_le_ediv hq (by omega)
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := h ((m - p) / q))).2
      (mt (hh _).1 (by omega)) 1
    exact ⟨DFinsupp.single (m - p) x, by
      rw [hD, coneMap_single, hx, (hv _).2 (by omega), sub_add_cancel]; simp⟩
  have high : ∀ m, -μ < m / q → Finsupp.single m (1 : k) ∈ LinearMap.range D := fun m hm => by
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := v (m / q))).2
      (mt (hv _).1 (by omega)) 1
    exact ⟨DFinsupp.single m x, by rw [hD, coneMap_single, hx, (hh _).2 hm]; simp⟩
  have key : ∀ (d : ℕ) m, ((1 - μ) * q - m).toNat = d →
      Finsupp.single m (1 : k) ∈ LinearMap.range D := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro m hd
      by_cases h1 : m / q < ν
      · exact low m h1
      by_cases h2 : -μ < m / q
      · exact high m h2
      have h3 : m < (1 - μ) * q := (Int.ediv_lt_iff_lt_mul hq).1 (by omega)
      obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := v (m / q))).2
        (mt (hv _).1 h1) 1
      have h4 : Finsupp.single m (1 : k) + h (m / q) x • Finsupp.single (m + p) 1 ∈
          LinearMap.range D :=
        ⟨DFinsupp.single m x, by
          rw [hD, coneMap_single, hx, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
      simpa using sub_mem h4 (Submodule.smul_mem _ (h (m / q) x)
        (ih ((1 - μ) * q - (m + p)).toNat (by omega) (m + p) rfl))
  rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := k) (ι := ℤ)).span_eq, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  simpa using key _ m rfl

/-- For `ν = 0` and `v 0 = h 0` the cokernel has dimension `max 0 (-p)`. -/
theorem finrank_coker_of_eq (hq : 0 < q) (hp : p ≠ 0) (hv : ∀ s, v s = 0 ↔ s < 0)
    (hh : ∀ s, h s = 0 ↔ 0 < s) (h0 : v 0 = h 0) :
    (finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
      (fun n => v (n / q)) (fun n => h (n / q)))) : ℤ) = max 0 (-p) := by
  set D := coneMap (W := fun n => V (n / q)) p (fun n => v (n / q)) (fun n => h (n / q)) with hD
  have hpos : ∀ n, q ≤ n → 0 < n / q := fun n hn =>
    (Int.le_ediv_iff_mul_le hq).2 (by linarith : (1 : ℤ) * q ≤ n)
  have hneg : ∀ n, n < 0 → n / q < 0 := fun n hn => (Int.ediv_lt_iff_lt_mul hq).2 (by simpa)
  have hzero : ∀ n, 0 ≤ n → n < q → n / q = 0 := fun n h1 h2 => Int.ediv_eq_zero_of_lt h1 h2
  -- the labels above `q` and below `p` are reached by one map alone
  have high : ∀ m, q ≤ m → Finsupp.single m (1 : k) ∈ LinearMap.range D := fun m hm => by
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := v (m / q))).2
      (mt (hv _).1 (by have := hpos m hm; omega)) 1
    exact ⟨DFinsupp.single m x, by rw [hD, coneMap_single, hx, (hh _).2 (hpos m hm)]; simp⟩
  have low : ∀ m, m < p → Finsupp.single m (1 : k) ∈ LinearMap.range D := fun m hm => by
    have h1 := hneg (m - p) (by omega)
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := h ((m - p) / q))).2
      (mt (hh _).1 (by omega)) 1
    exact ⟨DFinsupp.single (m - p) x, by
      rw [hD, coneMap_single, hx, (hv _).2 h1, sub_add_cancel]; simp⟩
  -- two labels at distance `p` are reached together
  have pair : ∀ n, 0 ≤ n → n < q →
      Finsupp.single n (1 : k) + Finsupp.single (n + p) 1 ∈ LinearMap.range D := fun n h1 h2 => by
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero (f := v (n / q))).2
      (mt (hv _).1 (by have := hzero n h1 h2; omega)) 1
    refine ⟨DFinsupp.single n x, ?_⟩
    have hx' : h (n / q) x = 1 := by
      revert x
      rw [hzero n h1 h2, ← h0]
      exact fun x hx => hx
    rw [hD, coneMap_single, hx, hx']
  set C := Finset.Ico (q + p) q with hC
  -- every label is reached modulo the labels in `[q + p, q)`
  have span : ∀ m, Finsupp.single m (1 : k) ∈
      LinearMap.range D ⊔ Finsupp.supported k k (C : Set ℤ) := by
    intro m
    by_cases hm : q + p ≤ m ∧ m < q
    · exact Submodule.mem_sup_right (Finsupp.single_mem_supported k 1 (Finset.mem_Ico.2 hm))
    by_cases hq' : q ≤ m
    · exact Submodule.mem_sup_left (high m hq')
    rcases lt_or_gt_of_ne hp with hp' | hp'
    · -- downwards from the top, in steps of `p`
      have key : ∀ d : ℕ, ∀ m, (q - m).toNat = d →
          Finsupp.single m (1 : k) ∈ LinearMap.range D ⊔ Finsupp.supported k k (C : Set ℤ) := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro m hd
          by_cases h1 : q ≤ m
          · exact Submodule.mem_sup_left (high m h1)
          by_cases h2 : q + p ≤ m
          · exact Submodule.mem_sup_right
              (Finsupp.single_mem_supported k 1 (Finset.mem_Ico.2 ⟨h2, by omega⟩))
          by_cases h3 : m < p
          · exact Submodule.mem_sup_left (low m h3)
          have h4 := pair (m - p) (by omega) (by omega)
          rw [sub_add_cancel] at h4
          simpa using sub_mem (Submodule.mem_sup_left (T := Finsupp.supported k k (C : Set ℤ)) h4)
            (ih (q - (m - p)).toNat (by omega) (m - p) rfl)
      exact key _ m rfl
    · -- upwards from the bottom, in steps of `p`
      have key : ∀ d : ℕ, ∀ m, m < q → (m - p + 1).toNat = d →
          Finsupp.single m (1 : k) ∈ LinearMap.range D := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro m h1 hd
          by_cases h3 : m < p
          · exact low m h3
          have h4 := pair (m - p) (by omega) (by omega)
          rw [sub_add_cancel] at h4
          simpa using sub_mem h4 (ih (m - p - p + 1).toNat (by omega) (m - p) (by omega) rfl)
      exact Submodule.mem_sup_left (key _ m (by omega) rfl)
  -- no combination supported in `[q + p, q)` is reached
  have disj : Disjoint (LinearMap.range D) (Finsupp.supported k k (C : Set ℤ)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ hy
    simp only [hC, Finsupp.mem_supported', SetLike.mem_coe, Finset.mem_Ico] at hy
    ext m
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hm : q + p ≤ m ∧ m < q
    · have key : ∀ d : ℕ, ∀ n, n < q → (n + 1).toNat = d → v (n / q) (a n) = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro n h1 hd
          by_cases h2 : n < 0
          · simp [(hv _).2 (hneg n h2)]
          have h3 := hy (n + p) (by omega)
          rw [hD, coneMap_apply, add_sub_cancel_right,
            ih (n + p + 1).toNat (by omega) (n + p) (by omega) rfl, zero_add] at h3
          have hz := hzero n (by omega) h1
          revert h3
          generalize a n = x
          revert x
          rw [hz, h0]
          exact fun x hx => hx
      rw [hD, coneMap_apply, key _ m hm.2 rfl, zero_add, (hh _).2 (hpos _ (by omega))]
      simp
    · exact hy m hm
  rw [finrank_quotient_of_isCompl C ⟨disj, ?_⟩, hC, Int.card_Ico, Int.toNat_eq_max, max_comm]
  · ring_nf
  · rw [codisjoint_iff, eq_top_iff, ← (Finsupp.basisSingleOne (R := k) (ι := ℤ)).span_eq,
      Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    simpa using span m

/-- **The index of the hat mapping cone.**  With `R` the sum of the `dim V s - 1`, the kernel and
the cokernel of the map of the cone are finite-dimensional and their dimensions differ by
`p + q R`. -/
theorem coneIndex_eq [∀ s, FiniteDimensional k (V s)] (hq : 0 < q) (hv : ∀ s, v s = 0 ↔ s < ν)
    (hh : ∀ s, h s = 0 ↔ -μ < s) {M : ℤ} (hM : ∀ s, M ≤ |s| → finrank k (V s) = 1) :
    FiniteDimensional k (LinearMap.ker (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
        (fun n => h (n / q)))) ∧
      FiniteDimensional k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
        (fun n => v (n / q)) (fun n => h (n / q)))) ∧
      (finrank k (LinearMap.ker (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
          (fun n => h (n / q)))) : ℤ) =
        finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
          (fun n => v (n / q)) (fun n => h (n / q)))) +
          (p + q * ∑ s ∈ Finset.Ico (-M) M, ((finrank k (V s) : ℤ) - 1)) := by
  -- a window `[-q L, q L)` beyond every threshold
  set L := |M| + |ν| + |μ| + |p| + 1 with hL
  have hMle := le_abs_self M
  have hp₀ := abs_nonneg p
  have hM₀ := abs_nonneg M
  have hν₁ := le_abs_self ν
  have hν₂ := neg_abs_le ν
  have hμ₁ := le_abs_self μ
  have hμ₂ := neg_abs_le μ
  have hqL : L ≤ q * L := le_mul_of_one_le_left (by omega) (by omega)
  have bij : ∀ s, M ≤ |s| → ∀ φ : V s →ₗ[k] k, φ ≠ 0 → Function.Bijective φ := fun s hs φ hφ => by
    have := (LinearMap.surjective_iff_ne_zero (f := φ)).2 hφ
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hM s hs, Module.finrank_self])).2 this, this⟩
  have hN : |p| ≤ q * L := by omega
  have hf : ∀ n, q * L ≤ n → Function.Bijective (v (n / q)) := fun n hn => by
      have : L ≤ n / q := (Int.le_ediv_iff_mul_le hq).2 (by linarith)
      exact bij _ (by have := le_abs_self (n / q); omega) _ (mt (hv _).1 (by omega))
  have hg : ∀ n, n < -(q * L) → Function.Bijective (h (n / q)) := fun n hn => by
      have : n / q < -L := (Int.ediv_lt_iff_lt_mul hq).2 (by linarith)
      exact bij _ (by have := neg_le_abs (n / q); omega) _ (mt (hh _).1 (by omega))
  have hf0 : ∀ n, n < -(q * L) + |p| → v (n / q) = 0 := fun n hn => (hv _).2 (by
      have h1 : n / q < -L + |p| + 1 := (Int.ediv_lt_iff_lt_mul hq).2 (by nlinarith)
      omega)
  have hg0 : ∀ n, q * L - |p| ≤ n → h (n / q) = 0 := fun n hn => (hh _).2 (by
      have h1 : L - |p| ≤ n / q := (Int.le_ediv_iff_mul_le hq).2 (by nlinarith)
      omega)
  obtain ⟨hker, hcok⟩ := finite_coneMap (W := fun n => V (n / q)) hN hf hg hf0 hg0
  have idx := finrank_coneMap (W := fun n => V (n / q)) hN hf hg hf0 hg0
  have hsum : ((∑ n ∈ Finset.Ico (-(q * L)) (q * L), finrank k (V (n / q)) : ℕ) : ℤ) =
      q * (2 * L) + q * ∑ s ∈ Finset.Ico (-M) M, ((finrank k (V s) : ℤ) - 1) := by
    have fib : ∀ s, (Finset.Ico (-(q * L)) (q * L)).filter (fun n => n / q = s) =
        if s ∈ Finset.Ico (-L) L then Finset.Ico (q * s) (q * (s + 1)) else ∅ := by
      intro s
      ext n
      have e1 : n / q = s ↔ q * s ≤ n ∧ n < q * (s + 1) := by
        rw [le_antisymm_iff, and_comm, ← Int.lt_add_one_iff (a := n / q),
          Int.le_ediv_iff_mul_le hq, Int.ediv_lt_iff_lt_mul hq, mul_comm q s, mul_comm q (s + 1)]
      split_ifs with hs <;> simp only [Finset.mem_filter, Finset.mem_Ico, e1] at *
      · refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
        constructor <;> nlinarith
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro h1 h2 h3
        rcases not_and_or.1 hs with h4 | h4 <;> nlinarith
    rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.Ico (-L) L) (g := fun n => n / q) (fun n hn => Finset.mem_Ico.2 (by
        rw [Finset.mem_Ico] at hn
        exact ⟨(Int.le_ediv_iff_mul_le hq).2 (by linarith),
          (Int.ediv_lt_iff_lt_mul hq).2 (by linarith)⟩))]
    have : ∀ s ∈ Finset.Ico (-L) L,
        ∑ n ∈ (Finset.Ico (-(q * L)) (q * L)).filter (fun n => n / q = s),
          (finrank k (V (n / q)) : ℤ) = q + q * ((finrank k (V s) : ℤ) - 1) := by
      intro s hs
      rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.1 hn).2], Finset.sum_const,
        fib, if_pos hs, Int.card_Ico, nsmul_eq_mul, show q * (s + 1) - q * s = q by ring,
        Int.toNat_of_nonneg hq.le]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico,
      nsmul_eq_mul, Int.toNat_of_nonneg (by omega), ← Finset.mul_sum,
      Finset.sum_subset (s₁ := Finset.Ico (-M) M) (s₂ := Finset.Ico (-L) L)
        (Finset.Ico_subset_Ico (by omega) (by omega)) (fun s hs hs' => by
          rw [Finset.mem_Ico] at hs hs'
          rw [hM s (by rcases abs_cases s with h1 | h1 <;> omega)]
          norm_num)]
    ring
  rw [hsum] at idx
  exact ⟨hker, hcok, by linarith⟩

/-- **The rank of the hat mapping cone for `p > 0`.**  With `R` the sum of the `dim V s - 1`, the
kernel and the cokernel have together dimension `p + 2 max 0 ((ν + μ - 1) q - p) + q R`. -/
theorem coneRank_of_pos [∀ s, FiniteDimensional k (V s)] (hq : 0 < q) (hp : 0 < p)
    (hv : ∀ s, v s = 0 ↔ s < ν) (hh : ∀ s, h s = 0 ↔ -μ < s) {M : ℤ}
    (hM : ∀ s, M ≤ |s| → finrank k (V s) = 1) :
    (finrank k (LinearMap.ker (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
        (fun n => h (n / q)))) : ℤ) +
      finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
        (fun n => v (n / q)) (fun n => h (n / q)))) =
      p + 2 * max 0 ((ν + μ - 1) * q - p) +
        q * ∑ s ∈ Finset.Ico (-M) M, ((finrank k (V s) : ℤ) - 1) := by
  obtain ⟨-, -, hidx⟩ := coneIndex_eq (p := p) hq hv hh hM
  rw [hidx]
  suffices (finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
      (fun n => v (n / q)) (fun n => h (n / q)))) : ℤ) = max 0 ((ν + μ - 1) * q - p) by
    rw [this]; ring
  rcases lt_or_ge 0 (ν + μ) with hν | hν
  · exact finrank_coker_of_pos hq hν hv hh
  · have h1 : (ν + μ - 1) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hq.le
    rw [max_eq_left (by omega), range_coneMap_eq_top hq hp hν hv hh]
    have : Subsingleton ((ℤ →₀ k) ⧸ (⊤ : Submodule k (ℤ →₀ k))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    simp [Module.finrank_zero_of_subsingleton]

/-- **The rank of the hat mapping cone.**  With `R` the sum of the `dim V s - 1`, the kernel and
the cokernel of the map of the cone of the coefficient `p / q`, `q > 0`, have together dimension
`p + 2 max 0 (max (2 ν - 1) 0 q - p) + q R`. -/
theorem coneRank_eq [∀ s, FiniteDimensional k (V s)] (hq : 0 < q) (hp : p ≠ 0) (hν : 0 ≤ ν)
    (hv : ∀ s, v s = 0 ↔ s < ν) (hh : ∀ s, h s = 0 ↔ -ν < s) (h0 : ν = 0 → v 0 = h 0) {M : ℤ}
    (hM : ∀ s, M ≤ |s| → finrank k (V s) = 1) :
    (finrank k (LinearMap.ker (coneMap (W := fun n => V (n / q)) p (fun n => v (n / q))
        (fun n => h (n / q)))) : ℤ) +
      finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
        (fun n => v (n / q)) (fun n => h (n / q)))) =
      p + 2 * max 0 (max (2 * ν - 1) 0 * q - p) +
        q * ∑ s ∈ Finset.Ico (-M) M, ((finrank k (V s) : ℤ) - 1) := by
  have hcoker : (finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap (W := fun n => V (n / q)) p
      (fun n => v (n / q)) (fun n => h (n / q)))) : ℤ) =
        max 0 (max (2 * ν - 1) 0 * q - p) := by
    rcases hν.lt_or_eq with h' | rfl
    · rw [finrank_coker_of_pos hq (by omega) hv hh, max_eq_left (show 0 ≤ 2 * ν - 1 by omega),
        two_mul]
    · rw [finrank_coker_of_eq hq hp hv (by simpa using hh) (h0 rfl)]
      norm_num
  obtain ⟨-, -, hidx⟩ := coneIndex_eq (p := p) hq hv hh hM
  linarith

end KnotFloer.HatCone
