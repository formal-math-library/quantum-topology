/-
The derivative of the covers of the resolved conifold at weights with sum zero.
-/
import Canon.Lemmas.GromovWitten.AnyLift.AtCalabiYau
import Canon.Lemmas.GromovWitten.AnyLift.ChernFlow

/-!
# The flow at weights with sum zero

Where the torus fixes the volume form of the resolved conifold, the terms of the derivative of the
sum over covers at the two fixed points cancel up to lower order in the infinite weight: the
products of the weights at the two points differ by the sign, and the leading term of the sum does
not depend on the places of the marked points.

## Main results

* `GromovWitten.AnyLift.twoSidedFlow_mem_orderLE`: the order of the derivative.
-/

noncomputable section

open Finset

namespace GromovWitten.AnyLift

variable {F : Type*} [Field F]

/-- Powers of two series with the same leading term. -/
theorem pow_sub_pow_mem_orderLE {x y : LaurentSeries (LaurentSeries F)} (hx : x ∈ orderLE (-1))
    (hy : y ∈ orderLE (-1)) (hxy : x - y ∈ orderLE (-2)) (n : ℕ) :
    x ^ n ∈ orderLE (-n) ∧ x ^ n - y ^ n ∈ orderLE (-n - 1) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, Nat.cast_zero, neg_zero]
    have h := laurentMap_C_mem_orderLE (1 : LaurentSeries F)
    rw [map_one] at h
    exact ⟨h, AddSubgroup.zero_mem _⟩
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = (x - y) * x ^ n + y * (x ^ n - y ^ n) := by ring
    rw [e, pow_succ']
    exact ⟨orderLE_mono (by omega) (mul_mem_orderLE hx ih.1), AddSubgroup.add_mem _
      (orderLE_mono (by omega) (mul_mem_orderLE hxy ih.1))
      (orderLE_mono (by omega) (mul_mem_orderLE hy ih.2))⟩

/-- The terms with raised marked points. -/
theorem mul_sum_map_mem_orderLE {G : Multiset ℕ → LaurentSeries (LaurentSeries F)} {n : ℤ}
    (hG : ∀ l, G l ∈ orderLE (l.sum + 2 * l.card + n)) {x : LaurentSeries (LaurentSeries F)} {p : ℕ}
    (hx : x ∈ orderLE (-((p + 1 : ℕ) : ℤ))) (l : Multiset ℕ) :
    x * (l.map fun j => G ((j + p) ::ₘ l.erase j)).sum ∈
      orderLE (l.sum + 2 * l.card + n - 1) := by
  rw [← Multiset.sum_map_mul_left]
  refine AddSubgroup.multiset_sum_mem _ _ fun f hf => ?_
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hf
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hj
  refine orderLE_mono ?_ (mul_mem_orderLE hx (hG _))
  simp only [Multiset.erase_cons_head, Multiset.sum_cons, Multiset.card_cons]
  push_cast
  omega

section

variable {P : Multiset ℕ → Multiset ℕ → LaurentSeries (LaurentSeries F)}
  (hP : ∀ k k', P k k' ∈ orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card))
  (hP' : ∀ k k' l l', k + k' = l + l' →
    P k k' - P l l' ∈ orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1))

include hP hP'

/-- The terms with new marked points at the two fixed points cancel. -/
theorem pow_mul_sub_pow_mul_mem_orderLE {x y u : LaurentSeries (LaurentSeries F)}
    (hx : x ∈ orderLE (-1)) (hy : y ∈ orderLE (-1)) (hxy : x - y ∈ orderLE (-2))
    (hu : u ∈ orderLE (-2)) {k k' l l' : Multiset ℕ} {n : ℕ} (h : l + k' = k + l')
    (hn : l.sum + 2 * l.card = k.sum + 2 * k.card + n + 2) :
    x ^ n * (u * P l k') - y ^ n * (u * P k l') ∈
      orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1) := by
  have e : x ^ n * (u * P l k') - y ^ n * (u * P k l') =
      (x ^ n - y ^ n) * u * P l k' + y ^ n * u * (P l k' - P k l') := by ring
  rw [e]
  exact AddSubgroup.add_mem _
    (orderLE_mono (by omega)
      (mul_mem_orderLE (mul_mem_orderLE (pow_sub_pow_mem_orderLE hx hy hxy n).2 hu) (hP l k')))
    (orderLE_mono (by omega) (mul_mem_orderLE
      (mul_mem_orderLE (pow_sub_pow_mem_orderLE hy hy (by simp) n).1 hu) (hP' l k' k l' h)))

variable [Algebra ℚ F]

/-- **The terms of the derivative at the two fixed points cancel** up to lower order. -/
theorem chernFlow_add_chernFlow_mem_orderLE {c c' W : LaurentSeries F}
    (hc : (HahnSeries.C c⁻¹ : LaurentSeries (LaurentSeries F)) ∈ orderLE (-1))
    (hc' : (HahnSeries.C c'⁻¹ : LaurentSeries (LaurentSeries F)) ∈ orderLE (-1))
    (h : (HahnSeries.C c⁻¹ - HahnSeries.C c'⁻¹ : LaurentSeries (LaurentSeries F)) ∈ orderLE (-2))
    (hW : ∀ j < - -2, W⁻¹.coeff j = 0) (N : ℕ) (k k' : Multiset ℕ) :
    chernFlow c W N (fun l => P l k') k + chernFlow c' (-W) N (P k) k' ∈
      orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1) := by
  have h0 (q : ℚ) : (HahnSeries.C (algebraMap ℚ (LaurentSeries F) q) :
      LaurentSeries (LaurentSeries F)) ∈ orderLE 0 := C_mem_orderLE fun j hj => by
    have h := RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries F))
      (HahnSeries.C.comp (algebraMap ℚ F))) q
    rw [h, RingHom.comp_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  have hW2 (i : ℤ) : HahnSeries.single i (2 * W)⁻¹ ∈ orderLE (-2) := by
    have h := mul_mem_orderLE (h0 2⁻¹) (single_mem_orderLE hW i)
    rwa [HahnSeries.C_apply, HahnSeries.single_mul_single, map_inv₀, map_ofNat, ← mul_inv,
      zero_add, zero_add] at h
  have hmain {u} (hu : u ∈ orderLE (-2)) {l l' n} (h1) (h2) :=
    pow_mul_sub_pow_mul_mem_orderLE hP hP' hc hc' h hu (k := k) (k' := k') (l := l) (l' := l')
      (n := n) h1 h2
  have hcons (i : ℕ) : i ::ₘ k + k' = k + i ::ₘ k' := by rw [Multiset.cons_add, Multiset.add_cons]
  simp only [chernFlow, mul_neg, inv_neg, map_neg, HahnSeries.single_neg]
  rw [add_add_add_comm, ← sum_add_distrib]
  refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun p _ => ?_) ?_
  · have h1 := hmain (single_mem_orderLE hW (-1)) (n := 2 * p + 2) (hcons (2 * p + 2))
      (by rw [Multiset.sum_cons, Multiset.card_cons]; omega)
    have h2 := mul_sum_map_mem_orderLE (G := fun l => P l k') (p := 2 * p + 1)
      (fun l => orderLE_mono (add_assoc _ _ _).le (hP l k'))
      (pow_sub_pow_mem_orderLE hc hc' h _).1 k
    have h3 := mul_sum_map_mem_orderLE (n := k.sum + 2 * k.card) (p := 2 * p + 1)
      (fun l => orderLE_mono (by omega) (hP k l))
      (pow_sub_pow_mem_orderLE hc' hc' (by simp) _).1 k'
    have h4 : HahnSeries.C c⁻¹ ^ (2 * p + 2) * (HahnSeries.C (2 * W)⁻¹ *
          ∑ i ∈ range (2 * p + 1), (-1) ^ i * P (i ::ₘ (2 * p - i) ::ₘ k) k') -
        HahnSeries.C c'⁻¹ ^ (2 * p + 2) * (HahnSeries.C (2 * W)⁻¹ *
          ∑ i ∈ range (2 * p + 1), (-1) ^ i * P k (i ::ₘ (2 * p - i) ::ₘ k')) ∈
        orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1) := by
      simp only [mul_sum, ← sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun i hi => ?_
      have h := mul_mem_orderLE (h0 ((-1) ^ i)) (hmain (hW2 0) (l := i ::ₘ (2 * p - i) ::ₘ k)
        (l' := i ::ₘ (2 * p - i) ::ₘ k') (n := 2 * p + 2)
        (by simp only [Multiset.cons_add, Multiset.add_cons])
        (by have := mem_range.1 hi; simp only [Multiset.sum_cons, Multiset.card_cons]; omega))
      have e (x y u f g s : LaurentSeries (LaurentSeries F)) :
        x * (u * (s * f)) - y * (u * (s * g)) = s * (x * (u * f) - y * (u * g)) := by ring
      rwa [zero_add, map_pow, map_neg, map_one, map_pow, map_neg, map_one, ← e] at h
    have e (b x y u v f g s s' t t' : LaurentSeries (LaurentSeries F)) :
        b * x * (u * f - s - v * t) + b * y * (-u * g - s' - -v * t') =
          b * (x * (u * f) - y * (u * g) - x * s - y * s' - (x * (v * t) - y * (v * t'))) := by ring
    rw [map_mul HahnSeries.C, map_mul HahnSeries.C, map_pow HahnSeries.C, map_pow HahnSeries.C, e]
    exact orderLE_mono (by omega) (mul_mem_orderLE (h0 _) (AddSubgroup.sub_mem _
      (AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ h1 (orderLE_mono (by omega) h2))
        (orderLE_mono (by omega) h3)) h4))
  · have h1 := hmain (hW2 (-1)) (n := 1) (hcons 1)
      (by rw [Multiset.sum_cons, Multiset.card_cons]; omega)
    have h2 := mul_mem_orderLE hc (mul_mem_orderLE (h0 (k.card / 2)) (hP k k'))
    have h3 := mul_mem_orderLE hc' (mul_mem_orderLE (h0 (k'.card / 2)) (hP k k'))
    have hn (n : ℕ) : algebraMap ℚ (LaurentSeries F) (n / 2) = n / 2 := by
      rw [map_div₀, map_natCast, map_ofNat]
    have e (x y u f g s s' : LaurentSeries (LaurentSeries F)) :
        x * (u * f + s) + y * (-u * g + s') = x * (u * f) - y * (u * g) + x * s + y * s' := by ring
    rw [pow_one, pow_one] at h1
    rw [hn] at h2 h3
    rw [e]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ h1 (orderLE_mono (by omega) h2))
      (orderLE_mono (by omega) h3)

end

variable [Algebra ℚ F]

/-- **The order of the derivative** of the sum over covers near infinite weights with sum zero. -/
theorem twoSidedFlow_mem_orderLE (d N : ℕ) (k k' : Multiset ℕ) :
    twoSidedFlow (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d N k k' ∈
      orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1) := by
  have hP := twoSidedSum_mem_orderLE (F := F) d
  have hP' := fun k k' l l' => twoSidedSum_sub_mem_orderLE (F := F) d (k := k) (k' := k')
    (l := l) (l' := l')
  set a : LaurentSeries F := HahnSeries.single (-1) 1 with ha
  have ha0 : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hb0 : -1 - a ≠ 0 := fun h => by
    have := congrArg (HahnSeries.coeff · 0) h
    simp [ha] at this
  have ha' : a⁻¹ = HahnSeries.single 1 1 := by rw [ha, HahnSeries.inv_single, inv_one, neg_neg]
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries F, (-1 - a)⁻¹ = -a⁻¹ * u := by
    refine ⟨(1 + PowerSeries.X)⁻¹, inv_eq_of_mul_eq_one_right ?_⟩
    have h := congrArg (HahnSeries.ofPowerSeries ℤ F)
      (PowerSeries.mul_inv_cancel (1 + PowerSeries.X) (by simp))
    rw [map_mul, map_add, map_one, HahnSeries.ofPowerSeries_X, ← ha'] at h
    linear_combination
      h + ((1 + PowerSeries.X : PowerSeries F)⁻¹ : PowerSeries F) * mul_inv_cancel₀ ha0
  have h1 : (HahnSeries.C a⁻¹ : LaurentSeries (LaurentSeries F)) ∈ orderLE (-1) :=
    C_mem_orderLE fun j hj => by rw [ha', HahnSeries.coeff_single_of_ne (by omega)]
  have h2 : (HahnSeries.C (-1 - a)⁻¹ : LaurentSeries (LaurentSeries F)) ∈ orderLE (-1) := by
    rw [hu, map_mul, map_neg]
    exact mul_mem_orderLE (AddSubgroup.neg_mem _ h1)
      (C_mem_orderLE (m := 0) fun j hj => by rw [PowerSeries.coeff_coe, if_pos (by omega)])
  have h3 := mul_mem_orderLE h1 h2
  rw [← map_mul, ← mul_inv] at h3
  have e1 : -1 - a + 1 = -a := by ring
  have e2 : -((a + 1) * -a) = -(a * (-1 - a)) := by ring
  rw [twoSidedFlow, e1, e2]
  refine chernFlow_add_chernFlow_mem_orderLE hP hP' h2 ?_ ?_ (fun j hj => ?_) N k k'
  · rw [inv_neg, map_neg]
    exact AddSubgroup.neg_mem _ h1
  · have e3 : (-1 - a)⁻¹ - (-a)⁻¹ = -(a * (-1 - a))⁻¹ := by
      field_simp
      ring
    rw [← map_sub, e3, map_neg]
    exact AddSubgroup.neg_mem _ h3
  · simpa using h3 0 j hj

end GromovWitten.AnyLift
