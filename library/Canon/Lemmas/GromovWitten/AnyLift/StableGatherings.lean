/-
Amplitudes with parts on the second axis without the unstable vertices.
-/
import Canon.Lemmas.GromovWitten.AnyLift.GatheringOrders
import Canon.Lemmas.GromovWitten.AnyLift.StableMarks

/-!
# Parts on the second axis without the unstable vertices

Leaving out the vertices of genus zero with one or two parts on the second axis alone divides the
sum over the gatherings, as an exponential, by the one of these vertices.  If the weight of the
second axis is `c/e` they have the leading terms `-c/(b x)` for one part and none for two.

## Main results

* `GromovWitten.AnyLift.gatheringSum_stableSeries`: the sum without the unstable vertices.
-/

noncomputable section

open GraphSum SplitProduct TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- No unstable vertex has a flag on the first axis. -/
theorem unstableSeries_cons (w : Fin 3 → K) (m : ℕ) (S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    unstableSeries w (Sum.inl (0, m) ::ₘ S) = 0 :=
  if_neg fun h => h.2 m (Multiset.mem_cons_self _ _)

@[simp]
theorem unstableSeries_zero (w : Fin 3 → K) : unstableSeries w 0 = 0 := by
  simp [unstableSeries]

/-- **Without the unstable vertices** the sum over the gatherings of flags `L` on the first axis and
parts `B` on the second one is a split product. -/
theorem gatheringSum_stableSeries (w : Fin 3 → K) {L : Multiset (Fin 3 × ℕ)}
    (hL : ∀ p ∈ L, p.1 = 0) (B : Multiset ℕ) :
    gatheringSum (stableSeries w) (L.map Sum.inl + B.map fun b => Sum.inl (1, b)) =
      splitMul (gatheringSum fun S => -unstableSeries w (S.map fun b => Sum.inl (1, b)))
        (fun S => gatheringSum (vertexSeries w) (L + S.map (Prod.mk 1))) B := by
  have h : stableSeries w = fun U => -unstableSeries w U + markedSeries w U := funext fun U => by
    rw [stableSeries]
    ring
  rw [h, gatheringSum_add_of_forall (markedSeries_zero w) (by simp) fun a ha S => ?_, splitMul_map]
  · refine splitMul_congr (fun S _ => ?_) fun S _ => ?_
    · rw [gatheringSum_map_eq]
    · rw [show vertexSeries w = fun U => markedSeries w (U.map Sum.inl) from
        funext fun U => (markedSeries_map_inl w U).symm, ← gatheringSum_map_eq, Multiset.map_add,
        Multiset.map_map]
      rfl
  · obtain ⟨⟨i, m⟩, hm, rfl⟩ := Multiset.mem_map.1 ha
    obtain rfl : i = 0 := hL _ hm
    rw [unstableSeries_cons, neg_zero]

/-! ### Orders -/

/-- The unstable vertices of parts on the second axis. -/
theorem unstableSeries_map (w : Fin 3 → K) {S : Multiset ℕ} (hS : S ≠ 0) (h2 : S.card ≤ 2) :
    unstableSeries w (S.map fun b => Sum.inl (1, b)) =
      HahnSeries.single (S.card - 2 : ℤ) (-vertexNumber 0 w (S.map (Prod.mk 1))) := by
  have h : (S.map fun b => Sum.inl ((1 : Fin 3), b) : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) =
      (S.map (Prod.mk (1 : Fin 3))).map Sum.inl := by
    rw [Multiset.map_map]
    rfl
  rw [unstableSeries, if_pos ⟨by simpa using h2, fun m hm => by simp at hm⟩, Multiset.card_map, h,
    markedSeries_map_inl, vertexSeries, if_neg (by simpa using hS), Multiset.card_map]
  refine congrArg _ ?_
  rw [HahnSeries.coeff_single_mul, one_mul, sub_self]
  exact (HahnSeries.ofPowerSeries_apply_coeff _ 0).trans (by simp)

/-- The order of one term. -/
theorem single_mem_orderLE {F : Type*} [CommRing F] {m : ℤ} {c : LaurentSeries F}
    (hc : ∀ j < -m, c.coeff j = 0) (i : ℤ) : HahnSeries.single i c ∈ orderLE m := fun k j hj => by
  rw [HahnSeries.coeff_single]
  split_ifs
  exacts [hc j hj, rfl]

/-- The leading term of one term. -/
theorem leading_single {F : Type*} [CommRing F] (m i : ℤ) (c : LaurentSeries F) :
    leading m (HahnSeries.single i c) = HahnSeries.single i (c.coeff (-m)) := by
  ext k
  rw [coeff_leading, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> rfl

variable {F : Type*} [Field F] [Algebra ℚ F] {w : Fin 3 → LaurentSeries F} {c : F}

/-- The unstable vertices for a large weight of the second axis. -/
theorem unstableSeries_order (h1 : w 1 = HahnSeries.single (-1) c) (hc : c ≠ 0)
    (h2 : ∀ j < -1, (w 0 * w 2).coeff j = 0) {S : Multiset ℕ} (hS : ∀ b ∈ S, 0 < b) :
    -unstableSeries w (S.map fun b => Sum.inl (1, b)) ∈ orderLE S.card ∧
      leading S.card (-unstableSeries w (S.map fun b => Sum.inl (1, b))) =
        if S.card = 1 then (S.map fun b : ℕ => HahnSeries.single (-1) (c / b)).prod else 0 := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  obtain rfl | h0 := eq_or_ne S 0
  · simp
  by_cases h3 : S.card ≤ 2
  swap
  · have h : unstableSeries w (S.map fun b => Sum.inl (1, b)) = 0 :=
      if_neg fun h => h3 (by simpa using h.1)
    rw [h, if_neg (by omega), neg_zero, map_zero]
    exact ⟨AddSubgroup.zero_mem _, rfl⟩
  rw [unstableSeries_map w h0 h3, ← HahnSeries.single_neg, neg_neg, leading_single]
  have hb : ∀ b ∈ S, flagParameter w (1, b) = HahnSeries.single (-1) (c / (b : F)) ∧ c / b ≠ 0 :=
    fun b hb => by
      have hb0 : (b : F) ≠ 0 := Nat.cast_ne_zero.2 (hS b hb).ne'
      refine ⟨?_, div_ne_zero hc hb0⟩
      have hb1 : (b : LaurentSeries F) ≠ 0 := by
        rw [← HahnSeries.single_zero_natCast]
        exact HahnSeries.single_ne_zero hb0
      rw [flagParameter, h1, div_eq_iff hb1, ← HahnSeries.single_zero_natCast,
        HahnSeries.single_mul_single, add_zero, div_mul_cancel₀ _ hb0]
  have h4 : S.card = 1 ∨ S.card = 2 := by
    have := Multiset.card_pos.2 h0
    omega
  rcases h4 with h4 | h4
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 h4
    have e : vertexNumber 0 w {(1, b)} = HahnSeries.single (-1) (c / (b : F)) :=
      (vertexNumber_eq 0 w fun _ : Fin 1 => ((1 : Fin 3), b)).trans
        ((GromovWitten.flagNumber_zero_one _ _).trans (hb b (Multiset.mem_singleton_self b)).1)
    simp only [Multiset.map_singleton, e, Multiset.card_singleton, if_true, Multiset.prod_singleton]
    refine ⟨single_mem_orderLE (fun j hj => ?_) _, ?_⟩
    · rw [HahnSeries.coeff_single_of_ne (by simpa using hj.ne)]
    · simp
  · obtain ⟨b, b', rfl⟩ := Multiset.card_eq_two.1 h4
    have hb1 := hb b (by simp)
    have hb2 := hb b' (by simp)
    have e : vertexNumber 0 w {(1, b), (1, b')} =
        HahnSeries.C (c / (c / b + c / b')) * (w 0 * w 2) := by
      refine (vertexNumber_eq 0 w ![((1 : Fin 3), b), (1, b')]).trans
        ((GromovWitten.flagNumber_zero_two w fun j => ?_).trans ?_)
      · fin_cases j
        exacts [by simpa [hb1.1] using hb1.2, by simpa [hb2.1] using hb2.2]
      · have hq : c / b + c / b' ≠ (0 : F) := by
          have h5 : (b : F) ≠ 0 := Nat.cast_ne_zero.2 (hS b (by simp)).ne'
          have h6 : (b' : F) ≠ 0 := Nat.cast_ne_zero.2 (hS b' (by simp)).ne'
          have h7 : (b : F) + b' ≠ 0 := by
            exact_mod_cast (Nat.add_pos_left (hS b (by simp)) b').ne'
          rw [div_add_div _ _ h5 h6, ← mul_comm c, ← mul_add, add_comm]
          exact div_ne_zero (mul_ne_zero hc h7) (mul_ne_zero h5 h6)
        have h8 : w 1 = HahnSeries.C (c / (c / b + c / b')) *
            HahnSeries.single (-1) (c / b + c / b') := by
          rw [h1, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, div_mul_cancel₀ _ hq]
        change w 0 * w 1 * w 2 / (flagParameter w (1, b) + flagParameter w (1, b')) = _
        rw [hb1.1, hb2.1, ← HahnSeries.single_add, div_eq_iff (HahnSeries.single_ne_zero hq)]
        linear_combination (w 0 * w 2) * h8
    have h9 : ∀ j < -1, (vertexNumber 0 w {(1, b), (1, b')}).coeff j = 0 := fun j hj => by
      rw [e, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, h2 j hj, smul_zero]
    rw [h4, show ({b, b'} : Multiset ℕ).map (Prod.mk (1 : Fin 3)) = {(1, b), (1, b')} from rfl,
      h9 _ (by norm_num), if_neg (by norm_num)]
    exact ⟨single_mem_orderLE (fun j hj => h9 j (by omega)) _, HahnSeries.single_eq_zero⟩

/-- **The unstable vertices in all gatherings**: in the leading term those with one part remain. -/
theorem gatheringSum_unstableSeries (h1 : w 1 = HahnSeries.single (-1) c) (hc : c ≠ 0)
    (h2 : ∀ j < -1, (w 0 * w 2).coeff j = 0) {B : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b) :
    gatheringSum (fun S => -unstableSeries w (S.map fun b => Sum.inl (1, b))) B ∈ orderLE B.card ∧
      leading B.card
        (gatheringSum (fun S => -unstableSeries w (S.map fun b => Sum.inl (1, b))) B) =
        (B.map fun b : ℕ => HahnSeries.single (-1) (c / b)).prod := by
  have h : ∀ S ≤ B, _ := fun S hS => unstableSeries_order h1 hc h2 fun b hb =>
    hB b (Multiset.mem_of_le hS hb)
  have h0 : -unstableSeries w ((0 : Multiset ℕ).map fun b => Sum.inl (1, b)) = 0 := by simp
  refine ⟨gatheringSum_mem_orderLE h0 fun S hS => (h S hS).1, ?_⟩
  rw [leading_gatheringSum h0 fun S hS => (h S hS).1, gatheringSum_eq_prod (by simp) fun S hS h1 =>
    (h S hS).2.trans (if_neg h1.ne')]
  refine congrArg _ (Multiset.map_congr rfl fun b hb => ?_)
  rw [(h {b} (Multiset.singleton_le.2 hb)).2, if_pos (Multiset.card_singleton b)]
  simp

end GromovWitten.AnyLift
