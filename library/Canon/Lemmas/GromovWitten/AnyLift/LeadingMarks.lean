/-
Orders and leading terms with marked points from those with parts on the second axis.
-/
import Canon.Lemmas.GromovWitten.AnyLift.MarkReplacement
import Canon.Lemmas.GromovWitten.AnyLift.Orders

/-!
# Marked points at weights with a small ratio

Let the ratio of the first two weights be the variable `e`.  A combination of vertices with parts on
the second axis may have an order in `1 / e` that grows by one with each part, and a leading term
that is a sum of products over the parts.  Then the same combination with marked points has an order
that grows by `k + 2` with each `ψ^k`, and its leading term is the sum of the products of the
coefficients at `b^(k+1)`.

## Main results

* `GromovWitten.AnyLift.sum_gatheringSum_marks`: the order and the leading term.
-/

noncomputable section

open Finset GraphSum HahnSeries Homfly.TorusKnot TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

variable {F : Type*} [Field F]

/-- Series that agree up to high powers of the coupling with series of bounded order. -/
theorem mem_orderLE_of_forall {m : ℤ} {f : LaurentSeries (LaurentSeries F)} {u : LaurentSeries F}
    (h : ∀ n : ℤ, ∃ g ∈ orderLE m, f - g ∈ startAt (LaurentSeries F) n ∧
      leading m g - u ∈ startAt F n) : f ∈ orderLE m ∧ leading m f = u := by
  refine ⟨fun i j hj => ?_, HahnSeries.ext (funext fun i => ?_)⟩
  · obtain ⟨g, hg, h1, -⟩ := h (i + 1)
    have e := h1 i (by omega)
    rw [coeff_sub, sub_eq_zero] at e
    rw [e, hg i j hj]
  · obtain ⟨g, hg, h1, h2⟩ := h (i + 1)
    have e := h1 i (by omega)
    have e' := h2 i (by omega)
    rw [coeff_sub, sub_eq_zero] at e e'
    rw [coeff_leading, e, ← coeff_leading, e']

/-- Finitely many Laurent series start at one power. -/
theorem exists_forall_mem_startAt {K I : Type*} [CommRing K] (s : Finset I)
    (f : I → LaurentSeries K) : ∃ n, ∀ i ∈ s, f i ∈ startAt K n := by
  classical
  obtain ⟨n, hn⟩ := (s.image fun i => -(f i).order).exists_le
  exact ⟨-n, fun i hi j hj => coeff_eq_zero_of_lt_order
    (by have := hn _ (mem_image_of_mem _ hi); omega)⟩

variable [Algebra ℚ F]

/-- **Marked points from parts**: the order grows by `k + 2` with each `ψ^k`, and the leading term
has the coefficients at `b^(k+1)` in the place of the functions of the parts `b`. -/
theorem sum_gatheringSum_marks {w : Fin 3 → LaurentSeries F} (hw : ∀ i, w i ≠ 0) {ε : F}
    (h0 : w 0 = C ε) (h1 : w 1 = single (-1) ε) {I J : Type*} {s : Finset I}
    {L : I → Multiset ((Fin 3 × ℕ) ⊕ ℕ)} {d : ℕ} (hL : ∀ i ∈ s, ∀ p, Sum.inl p ∈ L i → 0 < p.2)
    (hd : ∀ i ∈ s, ∀ m, Sum.inl (0, m) ∈ L i → m ≤ d) {H : I → LaurentSeries (LaurentSeries F)}
    {T : Multiset ((Fin 3 × ℕ) ⊕ ℕ) → LaurentSeries (LaurentSeries F)}
    (hT : ∀ X, T X = ∑ i ∈ s, H i * gatheringSum (stableSeries w) (L i + X))
    {N : Finset J} {t : J → LaurentSeries F} {u : J → ℕ → LaurentSeries F} {γ : J → ℕ → F}
    (hu0 : ∀ j b, u j b ∈ startAt F 1)
    (hu : ∀ j b (m : ℕ), (u j b).coeff (m + 1) = (b : F) ^ (m + 1) * γ j m) {n : ℤ}
    (h : ∀ B : Multiset ℕ, (∀ b ∈ B, 0 < b) →
      T (B.map fun b => Sum.inl (1, b)) ∈ orderLE (n + B.card) ∧
      leading (n + B.card) (T (B.map fun b => Sum.inl (1, b))) =
        ∑ j ∈ N, t j * (B.map (u j)).prod) (k : Multiset ℕ) :
    T (k.map Sum.inr) ∈ orderLE (n + ((k.map (· + 2)).sum : ℕ)) ∧
      leading (n + ((k.map (· + 2)).sum : ℕ)) (T (k.map Sum.inr)) =
        ∑ j ∈ N, t j * (k.map fun m : ℕ => single (m + 1 : ℤ) (ε ^ (m + 1) * γ j m)).prod := by
  suffices hB : ∀ B : Multiset ℕ, (∀ b ∈ B, 0 < b) →
      T (k.map Sum.inr + B.map fun b => Sum.inl (1, b)) ∈
        orderLE (n + ((k.map (· + 2)).sum : ℕ) + B.card) ∧
      leading (n + ((k.map (· + 2)).sum : ℕ) + B.card)
          (T (k.map Sum.inr + B.map fun b => Sum.inl (1, b))) =
        ∑ j ∈ N, t j * (k.map fun m : ℕ => single (m + 1 : ℤ) (ε ^ (m + 1) * γ j m)).prod *
          (B.map (u j)).prod by
    simpa using hB 0 (by simp)
  induction k using Multiset.induction_on with
  | empty => simpa using h
  | cons m k ih =>
    intro B hB
    set M : ℤ := n + ((k.map (· + 2)).sum : ℕ) + (B.card + 1 : ℕ) with hM
    set S : Multiset ((Fin 3 × ℕ) ⊕ ℕ) := k.map Sum.inr + B.map fun b => Sum.inl (1, b) with hS
    set P : J → LaurentSeries F := fun j => t j * (k.map fun m : ℕ =>
      single (m + 1 : ℤ) (ε ^ (m + 1) * γ j m)).prod * (B.map (u j)).prod with hP
    have hT' : ∀ b, 0 < b → T (Sum.inl (1, b) ::ₘ S) ∈ orderLE M ∧
        leading M (T (Sum.inl (1, b) ::ₘ S)) = ∑ j ∈ N, P j * u j b := fun b hb => by
      have e := ih (b ::ₘ B) fun x hx => (Multiset.mem_cons.1 hx).elim (fun h => h ▸ hb) (hB x)
      simp only [Multiset.map_cons, Multiset.add_cons, Multiset.card_cons, Multiset.prod_cons] at e
      refine ⟨e.1, e.2.trans (sum_congr rfl fun j _ => ?_)⟩
      rw [hP]
      ring
    have key := mem_orderLE_of_forall (m := M) (f := C ((w 1)⁻¹ ^ (m + 1)) * T (Sum.inr m ::ₘ S))
        (u := ∑ j ∈ N, P j * single (m + 1 : ℤ) (γ j m)) fun n₀ => by
      obtain ⟨n₁, hn₁⟩ := exists_forall_mem_startAt s H
      obtain ⟨n₂, hn₂⟩ := exists_forall_mem_startAt N P
      obtain ⟨l, hl⟩ := (s.image fun i => (L i + S).card).exists_le
      set N' := 2 * (n₀.natAbs + n₁.natAbs + n₂.natAbs + l) with hN'
      obtain ⟨c, hc, hcS⟩ := exists_sum_parts_sub_mem_startAt hw (by
        rw [h0, h1, ofPowerSeries_X, single_mul_single, one_mul, C_apply]
        rfl) N' d m
      have hc0 : ∀ b, (C ((c b : PowerSeries F) : LaurentSeries F) :
          LaurentSeries (LaurentSeries F)) ∈ orderLE 0 := fun b => C_mem_orderLE fun j hj => by
        rw [PowerSeries.coeff_coe, if_pos (by omega)]
      refine ⟨∑ b ∈ Icc 1 (N' + d), C ((c b : PowerSeries F) : LaurentSeries F) *
          T (Sum.inl (1, b) ::ₘ S), ?_, ?_, ?_⟩
      · refine sum_mem fun b hb => ?_
        simpa using mul_mem_orderLE (hc0 b) (hT' b (mem_Icc.1 hb).1).1
      · have e : ∀ i ∈ s, H i * (C ((w 1)⁻¹ ^ (m + 1)) *
            gatheringSum (stableSeries w) (Sum.inr m ::ₘ (L i + S)) - ∑ b ∈ Icc 1 (N' + d),
              C ((c b : PowerSeries F) : LaurentSeries F) *
                gatheringSum (stableSeries w) (Sum.inl (1, b) ::ₘ (L i + S))) ∈
            startAt (LaurentSeries F) n₀ := fun i hi => by
          refine startAt_anti ?_ (mul_mem_startAt (hn₁ i hi) (hcS (L i + S) ?_ ?_))
          · have := hl _ (mem_image_of_mem _ hi)
            omega
          · intro p hp
            simp only [hS, Multiset.mem_add, Multiset.mem_map, reduceCtorEq, and_false,
              exists_false, false_or, Sum.inl.injEq] at hp
            exact hp.elim (hL i hi p) fun ⟨b, hb, e⟩ => e ▸ hB b hb
          · intro p hp
            simp only [hS, Multiset.mem_add, Multiset.mem_map, reduceCtorEq, and_false,
              exists_false, or_false, Sum.inl.injEq, Prod.mk.injEq, one_ne_zero, false_and] at hp
            exact hd i hi p hp
        refine Eq.mp (congrArg (· ∈ startAt (LaurentSeries F) n₀) ?_) (sum_mem e)
        simp only [hT, mul_sub, mul_sum, sum_sub_distrib, Multiset.add_cons]
        rw [sum_comm (s := s)]
        exact congrArg₂ (· - ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
          (sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_left_comm _ _ _)
      · have e : ∀ j ∈ N, P j * (∑ b ∈ Icc 1 (N' + d), C (PowerSeries.constantCoeff (c b)) * u j b -
            single (m + 1 : ℤ) (γ j m)) ∈ startAt F n₀ := fun j hj => by
          refine startAt_anti ?_ (mul_mem_startAt (hn₂ j hj) (n := N' + 1) fun i hi => ?_)
          · omega
          · rw [coeff_sub, coeff_sum, coeff_single]
            rcases lt_or_ge i 1 with hi1 | hi1
            · rw [if_neg (by omega), sub_zero]
              refine sum_eq_zero fun b hb => ?_
              rw [C_mul_eq_smul, coeff_smul, hu0 j b i hi1, smul_zero]
            · obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = q + 1 := ⟨(i - 1).toNat, by omega⟩
              have e := congrArg PowerSeries.constantCoeff (hc q (by omega))
              simp only [map_sum, map_mul, map_pow, map_natCast, map_one, map_zero,
                apply_ite PowerSeries.constantCoeff] at e
              rw [sum_congr rfl fun b hb => show _ = PowerSeries.constantCoeff (c b) *
                (b : F) ^ (q + 1) * γ j q by
                  rw [C_mul_eq_smul, coeff_smul, hu j b, smul_eq_mul, mul_assoc],
                ← sum_mul, e, sub_eq_zero]
              by_cases hqm : q = m
              · simp [hqm]
              · rw [if_neg hqm, if_neg (by omega), zero_mul]
        refine Eq.mp (congrArg (· ∈ startAt F n₀) ?_) (sum_mem e)
        rw [map_sum]
        simp only [mul_sub, mul_sum, sum_sub_distrib]
        rw [sum_comm (s := N)]
        refine congrArg (· - _) (sum_congr rfl fun b hb => ?_)
        have hb1 := hT' b (mem_Icc.1 hb).1
        have e1 := leading_mul (hc0 b) hb1.1
        rw [zero_add, hb1.2, leading_C, PowerSeries.coeff_coe, if_neg (by simp)] at e1
        rw [e1, mul_sum]
        exact sum_congr rfl fun j _ => by simp [mul_left_comm]
    have hw1 : (C (w 1 ^ (m + 1)) : LaurentSeries (LaurentSeries F)) *
        C ((w 1)⁻¹ ^ (m + 1)) = 1 := by
      rw [← map_mul, ← mul_pow, mul_inv_cancel₀ (hw 1), one_pow, map_one]
    have hpow : w 1 ^ (m + 1) = single (-(m + 1 : ℤ)) (ε ^ (m + 1)) := by
      rw [h1, single_pow]
      congr 1
      simp
    have hC : (C (w 1 ^ (m + 1)) : LaurentSeries (LaurentSeries F)) ∈ orderLE (m + 1 : ℤ) :=
      C_mem_orderLE fun j hj => by rw [hpow, coeff_single_of_ne hj.ne]
    have h2 := mul_mem_orderLE hC key.1
    have h3 := leading_mul hC key.1
    rw [← mul_assoc, hw1, one_mul] at h2 h3
    rw [leading_C, hpow, coeff_single_same, key.2] at h3
    have hM' : n + (((m ::ₘ k).map (· + 2)).sum : ℕ) + B.card = m + 1 + M := by
      rw [hM, Multiset.map_cons, Multiset.sum_cons]
      push_cast
      ring
    have hs (j : J) : single (m + 1 : ℤ) (ε ^ (m + 1) * γ j m) =
        C (ε ^ (m + 1)) * single (m + 1 : ℤ) (γ j m) := by
      rw [C_apply, single_mul_single, zero_add]
    rw [hM']
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.prod_cons, hs]
    refine ⟨h2, h3.trans ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hP]
    ring

end GromovWitten.AnyLift
