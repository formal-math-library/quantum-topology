/-
Functions of all orders which gain integrability from each order to the next one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Middle orders in Lebesgue spaces

The sizes of a section with its derivatives up to each order are functions which gain integrability
from one order to the one before.  In dimension four the size of order `i` is bounded in `L^{2m/i}`
by that of order `m` in `L²`, so products of averages of sizes whose orders add up to `m` are in
`L²`.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_le_of_gain`: middle orders.
* `FurtherProofs.PropertyP.Majorant.exists_eLpNorm_le`: products of averages.
-/

open scoped ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {X α : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X} {g : ℕ → α → X → ℝ≥0∞}

/-- On a set of finite measure smaller exponents give smaller norms, up to a constant. -/
private theorem exists_eLpNorm_le_of_support_subset (hK : μ K ≠ ⊤) {p q : ℝ≥0∞} (hp : p ≠ 0)
    (hpq : p ≤ q) (hq : q ≠ ⊤) : ∃ C : ℝ≥0, ∀ f : X → ℝ≥0∞, Measurable f →
      Function.support f ⊆ K → eLpNorm f p μ ≤ C * eLpNorm f q μ := by
  set d := μ K ^ (1 / p.toReal - 1 / q.toReal)
  have hd : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
    (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)) (ENNReal.toReal_mono hq hpq))) hK
  refine ⟨d.toNNReal, fun f hf hfK => ?_⟩
  rw [ENNReal.coe_toNNReal hd, mul_comm]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K) hpq hf.aestronglyMeasurable
  rwa [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hfK,
    eLpNorm_restrict_eq_of_support_subset hfK] at h

/-- **Middle orders**: if the functions of each order are bounded in `L⁴` by those of the next order
in `L²`, and in all Lebesgue spaces of finite exponent by those of the next order in `L⁴`, then the
functions of order `i` are bounded in `L^{2m/i}` by those of order `m` in `L²`. -/
theorem exists_eLpNorm_le_of_gain (hK : μ K ≠ ⊤) (hg : ∀ i a, Measurable (g i a))
    (hs : ∀ i a, Function.support (g i a) ⊆ K) (hmono : Monotone g)
    (h2 : ∀ i, ∃ D : ℝ≥0, ∀ a, eLpNorm (g i a) 4 μ ≤ D * eLpNorm (g (i + 1) a) 2 μ)
    (h4 : ∀ n i, ∃ D : ℝ≥0, ∀ a,
      eLpNorm (g i a) (4 * (n + 1) : ℕ) μ ≤ D * eLpNorm (g (i + 1) a) 4 μ) {i m : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) : ∃ D : ℝ≥0, ∀ a,
      eLpNorm (g i a) (2 * ENNReal.ofReal (m / i)) μ ≤ D * eLpNorm (g m a) 2 μ := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hp : 2 * ENNReal.ofReal (m / i) ≠ 0 := by
    have : (0 : ℝ) < m / i := div_pos (by exact_mod_cast hi.trans him) hi0
    simp [this]
  obtain rfl | h3 := him.eq_or_lt
  · exact ⟨1, fun a => by simp [div_self hi0.ne']⟩
  obtain ⟨D₂, hD₂⟩ := h2 i
  obtain rfl | h3 := (Nat.succ_le_of_lt h3).eq_or_lt
  · have h5 : 2 * ENNReal.ofReal ((i.succ : ℕ) / i) ≤ 4 := by
      have h6 : ((i.succ : ℕ) : ℝ) / i ≤ 2 := by
        rw [div_le_iff₀ hi0, Nat.cast_succ]
        linarith [show (1 : ℝ) ≤ i by exact_mod_cast hi]
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h6)).trans_eq ?_
      norm_num
    obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_support_subset hK hp h5 (by simp)
    refine ⟨C * D₂, fun a => (hC _ (hg i a) (hs i a)).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hD₂ a)
  · have h5 : 2 * ENNReal.ofReal (m / i) ≤ (4 * (m + 1) : ℕ) := by
      have h6 : (m : ℝ) / i ≤ m := div_le_self (Nat.cast_nonneg m) (by exact_mod_cast hi)
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h6)).trans ?_
      rw [ENNReal.ofReal_natCast]
      norm_cast
      omega
    obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_support_subset hK hp h5 (ENNReal.natCast_ne_top _)
    obtain ⟨D₃, hD₃⟩ := h4 m i
    obtain ⟨D₄, hD₄⟩ := h2 (i + 1)
    refine ⟨C * D₃ * D₄, fun a => (hC _ (hg i a) (hs i a)).trans ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl ((hD₃ a).trans (mul_le_mul' le_rfl ((hD₄ a).trans
      (mul_le_mul' le_rfl (eLpNorm_mono_enorm fun x => hmono h3 a x)))))

/-- **Products of averages**: terms which are bounded by products of averages of functions whose
orders add up to `m` are bounded in square mean on sets of finite measure. -/
theorem Majorant.exists_eLpNorm_le (N : Majorant μ) (hK : μ K ≠ ⊤) {m : ℕ}
    (hg : ∀ i a, Measurable (g i a)) (h : ∀ i, 1 ≤ i → i ≤ m → ∃ D : ℝ≥0, ∀ a,
      eLpNorm (g i a) (2 * ENNReal.ofReal (m / i)) μ ≤ D) {t : α → X → ℝ≥0∞} {C : ℝ≥0}
    (ht : ∀ (a : α) (x : X) (R : ℝ≥0), 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → N.toFun (g i a) x ≤ R ^ i) → t a x ≤ C * R ^ m) :
    ∃ D : ℝ≥0, ∀ a, eLpNorm (t a) 2 (μ.restrict K) ≤ D := by
  set ν := μ.restrict K
  -- the bound at a point
  have hC (a : α) (x : X) : t a x ≤ (C + 1 : ℝ≥0) * (1 + ∑ i ∈ Finset.Icc 1 m,
      N.toFun (g i a) x ^ (i⁻¹ : ℝ)) ^ m := by
    set R := 1 + ∑ i ∈ Finset.Icc 1 m, N.toFun (g i a) x ^ (i⁻¹ : ℝ) with hR
    by_cases hRt : R = ⊤
    · have hm : m ≠ 0 := by
        rintro rfl
        simp [hR] at hRt
      rw [hRt, ENNReal.top_pow hm, ENNReal.mul_top (by simp)]
      exact le_top
    · have h1 : (R.toNNReal : ℝ≥0∞) = R := ENNReal.coe_toNNReal hRt
      rw [← h1]
      refine (ht a x R.toNNReal ?_ fun i hi him => ?_).trans ?_
      · rw [← ENNReal.coe_le_coe, h1, ENNReal.coe_one]
        exact le_self_add
      · rw [h1, ← ENNReal.rpow_inv_natCast_pow (Nat.one_le_iff_ne_zero.1 hi) (N.toFun (g i a) x)]
        refine pow_le_pow_left' ?_ i
        exact (Finset.single_le_sum (f := fun i : ℕ => N.toFun (g i a) x ^ (i⁻¹ : ℝ))
          (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨hi, him⟩)).trans le_add_self
      · gcongr
        exact le_self_add
  have hc (p : ℝ≥0∞) : eLpNorm (fun _ => (1 : ℝ)) p ν ≠ ⊤ := by
    have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hK.lt_top⟩
    exact (memLp_const (1 : ℝ)).2.ne
  obtain rfl | hm := m.eq_zero_or_pos
  · refine ⟨(C + 1) * (eLpNorm (fun _ => (1 : ℝ)) 2 ν).toNNReal, fun a => ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (hc 2)]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => ?_) 2
    simpa using hC a x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ≥0∞ := 2 * ENNReal.ofReal m with hp
  have hp1 : 1 ≤ p := by
    rw [hp, ENNReal.ofReal_natCast]
    norm_cast
    omega
  have hD (i : ℕ) : ∃ D : ℝ≥0, i ∈ Finset.Icc 1 m → ∀ a,
      eLpNorm (fun x => N.toFun (g i a) x ^ (i⁻¹ : ℝ)) p ν ≤ D := by
    by_cases hi : i ∈ Finset.Icc 1 m
    · obtain ⟨hi1, him⟩ := Finset.mem_Icc.1 hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
      obtain ⟨D, hD⟩ := h i hi1 him
      refine ⟨(N.bound * D) ^ (i⁻¹ : ℝ), fun _ a => ?_⟩
      have h1 := eLpNorm_enorm_rpow (μ := ν) (p := p) (N.toFun (g i a)) (inv_pos.2 hi0)
      have h2 : p * ENNReal.ofReal (i⁻¹) = 2 * ENNReal.ofReal (m / i) := by
        rw [hp, mul_assoc, ← ENNReal.ofReal_mul hm0.le, div_eq_mul_inv]
      have h3 : 1 ≤ 2 * ENNReal.ofReal (m / i) :=
        (ENNReal.one_le_ofReal.2 ((one_le_div hi0).2 (by exact_mod_cast him))).trans
          (le_mul_of_one_le_left zero_le one_le_two)
      simp only [enorm_eq_self] at h1
      rw [h1, h2, ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hi0.le), ENNReal.coe_mul]
      refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hi0.le)
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((N.eLpNorm_le (hg i a) h3).trans (mul_le_mul' le_rfl (hD a)))
    · exact ⟨0, fun h => absurd h hi⟩
  choose D hD using hD
  refine ⟨(C + 1) * ((eLpNorm (fun _ => (1 : ℝ)) p ν).toNNReal + ∑ i ∈ Finset.Icc 1 m, D i) ^ m,
    fun a => ?_⟩
  have hmeas (i : ℕ) : AEStronglyMeasurable (fun x => N.toFun (g i a) x ^ (i⁻¹ : ℝ)) ν :=
    ((N.measurable (hg i a)).pow_const _).aestronglyMeasurable
  set R : X → ℝ≥0∞ := (fun _ => ‖(1 : ℝ)‖ₑ) + ∑ i ∈ Finset.Icc 1 m,
    fun x => N.toFun (g i a) x ^ (i⁻¹ : ℝ) with hR
  have h1 : eLpNorm R p ν ≤
      (eLpNorm (fun _ => (1 : ℝ)) p ν).toNNReal + ∑ i ∈ Finset.Icc 1 m, (D i : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (hc p)]
    refine (eLpNorm_add_le aestronglyMeasurable_const
      (Finset.aestronglyMeasurable_sum _ fun i _ => hmeas i) hp1).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_enorm]
    · exact (eLpNorm_sum_le (fun i _ => hmeas i) hp1).trans
        (Finset.sum_le_sum fun i hi => hD i hi a)
  have h2 := eLpNorm_enorm_rpow (μ := ν) (p := 2) R hm0
  simp only [enorm_eq_self, ENNReal.rpow_natCast] at h2
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := fun x => R x ^ m) (c := C + 1)
    (ae_of_all _ fun x => ?_) 2).trans ?_
  · refine (hC a x).trans_eq ?_
    simp [hR]
  · rw [h2]
    push_cast
    exact mul_le_mul' le_rfl (pow_le_pow_left' h1 m)

end FurtherProofs.PropertyP
