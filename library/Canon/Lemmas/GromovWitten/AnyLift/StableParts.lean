/-
Marked points of a stable vertex as combinations of parts on the second axis.
-/
import Canon.Lemmas.GromovWitten.AnyLift.MarksOfParts
import Canon.Lemmas.GromovWitten.AnyLift.SeriesDerivation
import Canon.Lemmas.GromovWitten.AnyLift.StableMarks

/-!
# Marked points as combinations of parts

A flag on the second axis is a combination of marked points.  The converse holds up to a power of
the variable, for coefficients that also give the right node on a flag on the first axis.

## Main results

* `GromovWitten.AnyLift.coeff_stableSeries`: the coefficients of a stable vertex.
* `GromovWitten.AnyLift.coeff_stableSeries_mark`: a marked point as a combination of parts.
-/

noncomputable section

open Finset TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

/-- The coefficients of a series over the genus. -/
theorem coeff_genusSeries {K : Type*} [Field K] (N : ℕ → K) (g : ℕ) :
    (genusSeries N).coeff (2 * g) = (-1) ^ (g + 1) * N g := by
  rw [genusSeries, PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
  simp [Int.natAbs_mul]

/-- The other coefficients of a series over the genus. -/
theorem coeff_genusSeries_eq_zero {K : Type*} [Field K] (N : ℕ → K) {i : ℤ}
    (h : ∀ g : ℕ, 2 * g ≠ i) : (genusSeries N).coeff i = 0 := by
  rw [genusSeries, PowerSeries.coeff_coe]
  split_ifs with h0
  · rfl
  · rw [PowerSeries.coeff_mk, if_neg]
    rintro ⟨g, hg⟩
    exact h g (by omega)

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The connected vertex as a series over the genus. -/
theorem markedSeries_eq_genusSeries (w : Fin 3 → K) {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} (h : M ≠ 0) :
    markedSeries w M = HahnSeries.single ((M.card : ℤ) - 2) 1 * genusSeries fun g =>
      markedVertex g w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?) :=
  if_neg h

open Classical in
/-- **The coefficients of a stable vertex.** -/
theorem coeff_stableSeries (w : Fin 3 → K) {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} (h : M ≠ 0) (g : ℕ) :
    (stableSeries w M).coeff (2 * g + (M.card - 2)) =
      if g = 0 ∧ M.card ≤ 2 ∧ ∀ m, Sum.inl (0, m) ∉ M then 0 else (-1) ^ (g + 1) *
        markedVertex g w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?) := by
  have h1 : (markedSeries w M).coeff (2 * g + (M.card - 2)) = (-1) ^ (g + 1) *
      markedVertex g w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?) := by
    rw [markedSeries_eq_genusSeries w h, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right,
      coeff_genusSeries]
  rw [stableSeries, HahnSeries.coeff_sub, unstableSeries]
  by_cases h2 : M.card ≤ 2 ∧ ∀ m, Sum.inl (0, m) ∉ M
  · rw [if_pos h2, HahnSeries.coeff_single]
    rcases g.eq_zero_or_pos with rfl | hg
    · simp [h2]
    · rw [if_neg (by omega), sub_zero, h1, if_neg fun h => hg.ne' h.1]
  · rw [if_neg h2, if_neg fun h => h2 h.2, HahnSeries.coeff_zero, sub_zero, h1]

/-- The other coefficients of a stable vertex. -/
theorem coeff_stableSeries_eq_zero (w : Fin 3 → K) {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} {i : ℤ}
    (h : ∀ g : ℕ, 2 * g + (M.card - 2 : ℤ) ≠ i) : (stableSeries w M).coeff i = 0 := by
  obtain rfl | hM := eq_or_ne M 0
  · simp
  have h0 := h 0
  rw [stableSeries, HahnSeries.coeff_sub, markedSeries_eq_genusSeries w hM,
    HahnSeries.coeff_single_mul, coeff_genusSeries_eq_zero _ fun g hg => h g (by omega), mul_zero,
    unstableSeries, zero_sub, neg_eq_zero]
  split_ifs
  · rw [HahnSeries.coeff_single, if_neg (by omega)]
  · rfl

/-- A node between a flag and a marked point. -/
theorem markedVertex_zero_singleton_singleton (w : Fin 3 → K) (p : Fin 3 × ℕ) (k : ℕ) :
    markedVertex 0 w {p} {k} = (∏ i, w i) * (-flagParameter w p) ^ k := by
  have h := markedVertex_map 0 w (fun _ : Fin 1 => p) {k}
  rw [markedNumber, if_neg (Multiset.singleton_ne_zero k), if_pos (by simp)] at h
  simpa using h

/-- A node between two flags. -/
theorem markedVertex_zero_pair (w : Fin 3 → K) {p q : Fin 3 × ℕ} (hp : flagParameter w p ≠ 0)
    (hq : flagParameter w q ≠ 0) : markedVertex 0 w {p, q} 0 =
      (∏ i, w i) / (flagParameter w p + flagParameter w q) := by
  have h := markedVertex_map 0 w ![p, q] 0
  rw [markedNumber, if_pos rfl, flagNumber_zero_two _ (Fin.forall_fin_two.2 ⟨hp, hq⟩),
    ← Fin.prod_univ_three] at h
  exact h

/-- The flags and the marked points of a multiset of both. -/
theorem card_filterMap_add_card_filterMap {A B : Type*} (S : Multiset (A ⊕ B)) :
    (S.filterMap Sum.getLeft?).card + (S.filterMap Sum.getRight?).card = S.card := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | cons x S ih =>
    rcases x with x | x
    · rw [Multiset.filterMap_cons_some Sum.getLeft? _ _ rfl,
        Multiset.filterMap_cons_none _ _ rfl, Multiset.card_cons, Multiset.card_cons]
      omega
    · rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.filterMap_cons_some Sum.getRight? _ _ rfl,
        Multiset.card_cons, Multiset.card_cons]
      omega

/-- **A marked point as a combination of parts** on the second axis, at the coefficients that see no
large powers of its cotangent class. -/
theorem coeff_stableSeries_mark {R : Type*} [CommRing R] [Algebra ℚ R] (ι : R →+* K) {e : R}
    {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) (he : ι e * w 1 = w 0) {N M k : ℕ} {c : ℕ → R}
    (h1 : ∀ j < N, ∑ b ∈ Icc 1 M, c b * (b : R) ^ (j + 1) = if j = k then 1 else 0)
    {S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} (h2 : ∀ m, Sum.inl (0, m) ∈ S →
      ∑ b ∈ Icc 1 M, ι (c b) * (b / (1 + ι e * b / m)) = (-ι e / m) ^ k)
    (hpos : ∀ p, Sum.inl p ∈ S → 0 < p.2)
    (hne : ∀ m, Sum.inl (0, m) ∈ S → ∀ b ∈ Icc 1 M, 1 + ι e * b / m ≠ 0) {i : ℤ}
    (hi : 3 * i < 2 * N) :
    (HahnSeries.C ((w 1)⁻¹ ^ (k + 1)) * stableSeries w (Sum.inr k ::ₘ S)).coeff i =
      (∑ b ∈ Icc 1 M, HahnSeries.C (ι (c b)) * stableSeries w (Sum.inl (1, b) ::ₘ S)).coeff i := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  simp only [HahnSeries.coeff_sum, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hg : ∃ g : ℕ, 2 * g + (S.card - 1 : ℤ) = i
  swap
  · have h0 (x) : (stableSeries w (x ::ₘ S)).coeff i = 0 := coeff_stableSeries_eq_zero w fun g h =>
      hg ⟨g, by rw [← h, Multiset.card_cons]; push_cast; ring⟩
    simp only [h0, mul_zero, sum_const_zero]
  obtain ⟨g, rfl⟩ := hg
  have hA (x) : (stableSeries w (x ::ₘ S)).coeff (2 * g + (S.card - 1)) =
      if g = 0 ∧ S.card ≤ 1 ∧ ∀ m, Sum.inl (0, m) ∉ x ::ₘ S then 0 else (-1) ^ (g + 1) *
        markedVertex g w ((x ::ₘ S).filterMap Sum.getLeft?)
          ((x ::ₘ S).filterMap Sum.getRight?) := by
    have h := coeff_stableSeries w (Multiset.cons_ne_zero (a := x) (m := S)) g
    rw [Multiset.card_cons, show (((S.card + 1 : ℕ) : ℤ) - 2) = S.card - 1 by push_cast; ring] at h
    simpa using h
  have hcard := card_filterMap_add_card_filterMap S
  set L := S.filterMap Sum.getLeft? with hL
  set r := S.filterMap Sum.getRight? with hr
  have hm : (stableSeries w (Sum.inr k ::ₘ S)).coeff (2 * g + (S.card - 1)) =
      if g = 0 ∧ S.card ≤ 1 ∧ ∀ m, Sum.inl (0, m) ∉ S then 0 else (-1) ^ (g + 1) *
        markedVertex g w L (k ::ₘ r) := by
    rw [hA, Multiset.filterMap_cons_none _ _ rfl, Multiset.filterMap_cons_some Sum.getRight? _ _ rfl]
    simp [hL, hr]
  have hp (b) : (stableSeries w (Sum.inl (1, b) ::ₘ S)).coeff (2 * g + (S.card - 1)) =
      if g = 0 ∧ S.card ≤ 1 ∧ ∀ m, Sum.inl (0, m) ∉ S then 0 else (-1) ^ (g + 1) *
        markedVertex g w ((1, b) ::ₘ L) r := by
    rw [hA, Multiset.filterMap_cons_some Sum.getLeft? _ _ rfl, Multiset.filterMap_cons_none _ _ rfl]
    simp [hL, hr]
  simp only [hm, hp]
  by_cases hu : g = 0 ∧ S.card ≤ 1 ∧ ∀ m, Sum.inl (0, m) ∉ S
  · simp [hu]
  simp only [if_neg hu, mul_left_comm _ ((-1 : K) ^ (g + 1)), ← mul_sum]
  congr 1
  have hy (b : ℕ) : (flagParameter w (1, b))⁻¹ = (w 1)⁻¹ * b := by
    rw [flagParameter, inv_div, div_eq_inv_mul]
  by_cases hs : 1 < 2 * g + S.card
  · have hN : 3 * g + L.card + r.card ≤ N + 1 := by omega
    have hs' : 1 < 2 * g + L.card + r.card := by omega
    have h3 (j) (hj : j ∈ range N) : ∑ b ∈ Icc 1 M, ι (c b) *
        ((flagParameter w (1, b))⁻¹ ^ (j + 1) * markedVertex g w L (j ::ₘ r)) =
          if j = k then (w 1)⁻¹ ^ (k + 1) * markedVertex g w L (k ::ₘ r) else 0 := by
      have h := congrArg ι (h1 j (mem_range.1 hj))
      rw [map_sum, apply_ite ι, map_one, map_zero] at h
      simp only [map_mul, map_pow, map_natCast] at h
      simp only [hy, mul_pow]
      rw [sum_congr rfl fun b _ => show _ = ι (c b) * (b : K) ^ (j + 1) *
        ((w 1)⁻¹ ^ (j + 1) * markedVertex g w L (j ::ₘ r)) by ring, ← sum_mul, h]
      split_ifs with hjk
      · rw [hjk, one_mul]
      · rw [zero_mul]
    rw [sum_congr rfl fun b _ => by rw [markedVertex_cons w (1, b) L r hs' hN, mul_sum], sum_comm,
      sum_congr rfl h3, sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [mem_range] at hk
      have h4 := markedVertex_cons w (1, 1) L r hs' (N := k + 1) (by omega)
      rw [sum_range_succ, ← markedVertex_cons w (1, 1) L r hs' (N := k) (by omega), left_eq_add,
        hy, Nat.cast_one, mul_one] at h4
      exact h4
  · obtain rfl : g = 0 := by omega
    have hS : ∃ m, Sum.inl (0, m) ∈ S := by
      by_contra h
      exact hu ⟨rfl, by omega, not_exists.1 h⟩
    obtain ⟨m, hmS⟩ := hS
    obtain ⟨s, rfl⟩ := Multiset.card_eq_one.1
      (le_antisymm (by omega) (Multiset.card_pos_iff_exists_mem.2 ⟨_, hmS⟩))
    obtain rfl := Multiset.mem_singleton.1 hmS
    have hw1 := hw 1
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (hpos _ hmS).ne'
    have e1 (b) (hb : b ∈ Icc 1 M) : ι (c b) * markedVertex 0 w ((1, b) ::ₘ L) r =
        (∏ i, w i) / w 1 * (ι (c b) * (b / (1 + ι e * b / m))) := by
      have hb0 : (b : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (mem_Icc.1 hb).1)
      have h := hne m hmS b hb
      refine (congrArg (ι (c b) * ·) (markedVertex_zero_pair w (p := (1, b)) (q := (0, m))
        (div_ne_zero hw1 hb0) (div_ne_zero (hw 0) hm0))).trans ?_
      rw [flagParameter, flagParameter, ← he, show w 1 / (b : K) + ι e * w 1 / m =
        w 1 / b * (1 + ι e * b / m) by field_simp]
      field_simp
    rw [sum_congr rfl e1, ← mul_sum, h2 m hmS]
    refine (congrArg _ (markedVertex_zero_singleton_singleton w (0, m) k)).trans ?_
    rw [flagParameter, ← he, neg_div, neg_pow, neg_pow (ι e / m), div_pow, div_pow, mul_pow, inv_pow]
    field_simp
    ring

end GromovWitten.AnyLift
