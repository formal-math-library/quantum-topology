/-
Power series of the commutator with a series.
-/
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.RingTheory.GradedCompletionConj
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NoncommRing

/-!
# Power series in `ad x`

For a series `x` without constant term and a power series `p`, `adSeries p x v` is `p (ad x) v`.

## Main results

* `GoldmanTuraev.adSeries_mul`: products of power series go to composites.
* `GoldmanTuraev.exp_commutator_toddSeries`: with `φ(z) = z / (1 - e^{-z})`, the commutator of
  `e^x` with `φ (ad x) v` is `e^x [x, v]`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {X Y : Type*}

/-- The value `p (ad x)` of a power series at the commutator with `x`. -/
def adSeries (p : PowerSeries K) (x : Ass K X) : Ass K X →ₗ[K] Ass K X :=
  Ass.sum ∘ₗ LinearMap.pi fun m => PowerSeries.coeff m p • adLeft x ^ m

theorem coeff_adSeries (p : PowerSeries K) (x v : Ass K X) (w : List X) :
    Ass.coeff w (adSeries p x v) =
      ∑ m ∈ range (w.length + 1), PowerSeries.coeff m p * Ass.coeff w ((adLeft x ^ m) v) := by
  simp [adSeries, Ass.coeff_sum]

theorem adLeft_pow_mem {x : Ass K X} (hx : Ass.coeff [] x = 0) (m : ℕ) (v : Ass K X) :
    (adLeft x ^ m) v ∈ degreeGE (gradedPart K X) m :=
  (raisesDegree_adLeft (Ass.mem_degreeGE_one_iff.2 hx)).pow_apply_mem_self m v

theorem adSeries_C (c : K) (x v : Ass K X) : adSeries (PowerSeries.C c) x v = c • v :=
  Ass.ext fun w => by
    rw [coeff_adSeries, sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [PowerSeries.coeff_C, hm]
    · simp

theorem adSeries_one (x v : Ass K X) : adSeries 1 x v = v := by
  rw [← map_one PowerSeries.C, adSeries_C, one_smul]

theorem adSeries_X {x : Ass K X} (hx : Ass.coeff [] x = 0) (v : Ass K X) :
    adSeries PowerSeries.X x v = adLeft x v :=
  Ass.ext fun w => by
    rw [coeff_adSeries]
    rcases Nat.eq_zero_or_pos w.length with h | h
    · rw [h, sum_range_one, PowerSeries.coeff_zero_X, zero_mul, eq_comm]
      exact Ass.mem_degreeGE_iff_coeff.1 (by simpa using adLeft_pow_mem hx 1 v) w (by omega)
    · rw [sum_eq_single 1]
      · simp
      · intro m _ hm
        simp [PowerSeries.coeff_X, hm]
      · intro h'
        exact absurd (mem_range.2 (by omega)) h'

theorem adSeries_sub (p q : PowerSeries K) (x v : Ass K X) :
    adSeries (p - q) x v = adSeries p x v - adSeries q x v :=
  Ass.ext fun w => by simp [coeff_adSeries, sub_mul, sum_sub_distrib]

/-- Products of power series go to composites. -/
theorem adSeries_mul (p q : PowerSeries K) {x : Ass K X} (hx : Ass.coeff [] x = 0) (v : Ass K X) :
    adSeries (p * q) x v = adSeries p x (adSeries q x v) := by
  refine Ass.ext fun w => ?_
  set N := w.length + 1
  let F : ℕ → K := fun k => Ass.coeff w ((adLeft x ^ k) v)
  have hF : ∀ k, N ≤ k → F k = 0 := fun k hk =>
    Ass.mem_degreeGE_iff_coeff.1 (adLeft_pow_mem hx k v) w (by omega)
  have h2 : ∀ m, Ass.coeff w ((adLeft x ^ m) (adSeries q x v)) =
      ∑ j ∈ range N, PowerSeries.coeff j q * F (m + j) := by
    intro m
    have e : adSeries q x v - ∑ j ∈ range N, PowerSeries.coeff j q • (adLeft x ^ j) v ∈
        degreeGE (gradedPart K X) N :=
      Ass.sum_sub_partial_mem_degreeGE
        (fun j => Submodule.smul_mem _ _ (adLeft_pow_mem hx j v)) N
    have h := Ass.mem_degreeGE_iff_coeff.1 (degreeGE_antitone _ (Nat.le_add_right N m)
      ((raisesDegree_adLeft (Ass.mem_degreeGE_one_iff.2 hx)).pow_apply_mem m e)) w (by omega)
    rw [map_sub, map_sub, map_sum, map_sum, sub_eq_zero] at h
    rw [h]
    simp only [map_smul, smul_eq_mul, F, pow_add, Module.End.mul_apply]
  rw [coeff_adSeries, coeff_adSeries]
  simp only [h2, mul_sum]
  rw [← sum_product' (f := fun m j => PowerSeries.coeff m p * (PowerSeries.coeff j q * F (m + j))),
    ← sum_fiberwise_of_maps_to (g := fun mj : ℕ × ℕ => mj.1 + mj.2) (t := range (N + N))
      (fun mj h => by simp only [mem_product, mem_range] at h ⊢; omega)]
  rw [← sum_subset (range_subset_range.2 (Nat.le_add_right N N)) (fun k _ hk => ?_)]
  · refine sum_congr rfl fun k hk => ?_
    rw [PowerSeries.coeff_mul, sum_mul]
    refine sum_congr ?_ fun mj h => ?_
    · ext mj
      simp only [mem_range] at hk
      simp only [mem_antidiagonal, mem_filter, mem_product, mem_range]
      exact ⟨fun h => ⟨⟨by omega, by omega⟩, h⟩, fun h => h.2⟩
    · simp only [mem_filter] at h
      rw [h.2, mul_assoc]
  · refine sum_eq_zero fun mj h => ?_
    simp only [mem_filter] at h
    rw [h.2, hF k (by simp at hk; omega), mul_zero, mul_zero]

/-- Linear maps of series that keep starting degrees and intertwine two commutators intertwine
their power series. -/
theorem map_adSeries {L : Ass K X →ₗ[K] Ass K Y}
    (hL : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, L f ∈ degreeGE (gradedPart K Y) m)
    (p : PowerSeries K) {x : Ass K X} (hx : Ass.coeff [] x = 0) {y : Ass K Y}
    (h : ∀ f, L (adLeft x f) = adLeft y (L f)) (v : Ass K X) :
    L (adSeries p x v) = adSeries p y (L v) := by
  refine Ass.ext fun w => ?_
  have e : adSeries p x v - ∑ m ∈ range (w.length + 1), PowerSeries.coeff m p • (adLeft x ^ m) v ∈
      degreeGE (gradedPart K X) (w.length + 1) :=
    Ass.sum_sub_partial_mem_degreeGE (fun m => Submodule.smul_mem _ _ (adLeft_pow_mem hx m v)) _
  have h' := Ass.mem_degreeGE_iff_coeff.1 (hL _ _ e) w (by omega)
  rw [map_sub, map_sub, map_sum, map_sum, sub_eq_zero] at h'
  rw [h', coeff_adSeries]
  have hm : ∀ m, L ((adLeft x ^ m) v) = (adLeft y ^ m) (L v) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, hm]

variable [CharZero K]

/-- The series `φ(z) = z / (1 - e^{-z})`. -/
def toddSeries (K : Type*) [Field K] [CharZero K] : PowerSeries K :=
  (PowerSeries.mk fun m => (-1 : K) ^ m / (m + 1).factorial)⁻¹

theorem toddSeries_mul_mk :
    toddSeries K * PowerSeries.mk (fun m => (-1 : K) ^ m / (m + 1).factorial) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem constantCoeff_toddSeries : PowerSeries.constantCoeff (toddSeries K) = 1 := by
  simp [toddSeries]

/-- The conjugation rule `v e^x = e^x (e^{-ad x} v)`. -/
theorem mul_exp_eq_exp_mul_adSeries {x : Ass K X} (hx : Ass.coeff [] x = 0) (v : Ass K X) :
    v * exp x = exp x * adSeries (PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) x v := by
  have hx' : -x ∈ degreeGE (gradedPart K X) 1 :=
    Submodule.neg_mem _ (Ass.mem_degreeGE_one_iff.2 hx)
  have h := exp_mul_eq_expOp_adLeft_mul_exp hx' v
  have e : expOp (adLeft (-x)) v =
      adSeries (PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) x v := by
    have hneg : adLeft (-x) = -adLeft x := by
      refine LinearMap.ext fun y => ?_
      refine Subtype.ext ?_
      simp only [LinearMap.neg_apply, adLeft_apply, Subalgebra.coe_sub, Subalgebra.coe_mul,
        Subalgebra.coe_neg]
      noncomm_ring
    refine Ass.ext fun w => ?_
    rw [coeff_adSeries, Ass.coeff_eq_repr_component, component_expOp, map_sum,
      Finsupp.finsetSum_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [← neg_one_smul K (adLeft x)] at hneg
    rw [hneg, smul_pow, LinearMap.smul_apply, map_smul, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, ← Ass.coeff_eq_repr_component, PowerSeries.coeff_mk, smul_eq_mul,
      smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [e] at h
  have h1 : exp x * (exp (-x) * v) * exp x =
      exp x * (adSeries (PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) x v * exp (-x)) *
        exp x := by rw [h]
  rw [← mul_assoc (exp x) (exp (-x)) v, Ass.exp_mul_exp_neg hx, one_mul] at h1
  rw [h1, mul_assoc, mul_assoc, Ass.exp_neg_mul_exp hx, mul_one]

/-- **The commutator of `e^x` with `φ (ad x) v` is `e^x [x, v]`.** -/
theorem exp_commutator_toddSeries {x : Ass K X} (hx : Ass.coeff [] x = 0) (v : Ass K X) :
    exp x * adSeries (toddSeries K) x v - adSeries (toddSeries K) x v * exp x =
      exp x * (x * v - v * x) := by
  rw [mul_exp_eq_exp_mul_adSeries hx, ← mul_sub, ← adSeries_mul _ _ hx, ← adSeries_sub,
    ← adLeft_apply, ← adSeries_X hx]
  have e : (1 - PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) =
      PowerSeries.X * PowerSeries.mk (fun m => (-1 : K) ^ m / (m + 1).factorial) := by
    refine PowerSeries.ext fun m => ?_
    cases m with
    | zero => simp
    | succ m => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, pow_succ, neg_div]
  congr 1
  rw [show toddSeries K - (PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) * toddSeries K =
    (1 - PowerSeries.mk fun m => (-1 : K) ^ m / m.factorial) * toddSeries K by ring, e,
    mul_assoc, mul_comm _ (toddSeries K), toddSeries_mul_mk, mul_one]

end GoldmanTuraev

end
