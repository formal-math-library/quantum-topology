/-
The decreasing sequences of levels between `0` and `h`, and their volume `h ^ d / d!`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The simplex of decreasing sequences of levels

The coefficients of degree `d` of the Kontsevich integral are integrals over the sequences of
levels `h > τ 0 > τ 1 > … > τ (d - 1) > 0`.  These sequences form a simplex of volume
`h ^ d / d!`: the sequences of `d + 1` levels are the pairs of a highest level `t` and a sequence
of `d` levels below `t`, so the volume is obtained by integrating `t ^ d / d!` over `t`.

## Main definitions

* `Kontsevich.levelSimplex d h`: the set of the decreasing sequences of `d` levels strictly
  between `0` and `h`.

## Main results

* `Kontsevich.volume_levelSimplex`: its volume is `h ^ d / d!`.
* `Kontsevich.setIntegral_levelSimplex_const`: the integral of a constant over it.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

/-- The decreasing sequences of `d` levels strictly between `0` and `h`. -/
def levelSimplex (d : ℕ) (h : ℝ) : Set (Fin d → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j, 0 < τ j ∧ τ j < h}

/-- The decreasing sequences of levels between `0` and `h` form a measurable set. -/
theorem measurableSet_levelSimplex (d : ℕ) (h : ℝ) : MeasurableSet (levelSimplex d h) := by
  have hset : levelSimplex d h = (⋂ i, ⋂ j, {τ : Fin d → ℝ | i < j → τ j < τ i}) ∩
      ⋂ j, {τ : Fin d → ℝ | 0 < τ j ∧ τ j < h} := by
    ext τ
    simp only [levelSimplex, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun hτ => ⟨fun i j hij => hτ.1 hij, hτ.2⟩, fun hτ => ⟨fun i j hij => hτ.1 i j hij, hτ.2⟩⟩
  rw [hset]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun j => ?_)
  · by_cases hij : i < j
    · simp only [hij, forall_true_left]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hij, false_imp_iff, Set.ofPred_true]
      exact MeasurableSet.univ
  · exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_lt (measurable_pi_apply j) measurable_const)

/-- A sequence of `d + 1` levels is decreasing between `0` and `h` exactly when its first level
`t` lies between `0` and `h` and the other levels are decreasing between `0` and `t`. -/
theorem mem_levelSimplex_succ {d : ℕ} {h : ℝ} (τ : Fin (d + 1) → ℝ) :
    τ ∈ levelSimplex (d + 1) h ↔
      0 < τ 0 ∧ τ 0 < h ∧ (fun j => τ (Fin.succ j)) ∈ levelSimplex d (τ 0) := by
  constructor
  · rintro ⟨hanti, hreg⟩
    exact ⟨(hreg 0).1, (hreg 0).2, fun i j hij => hanti (Fin.succ_lt_succ_iff.2 hij),
      fun j => ⟨(hreg _).1, hanti (Fin.succ_pos j)⟩⟩
  · rintro ⟨h0, h1, hanti, hreg⟩
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact (hreg j).2
        | succ i => exact hanti (Fin.succ_lt_succ_iff.1 hij)
    · induction j using Fin.cases with
      | zero => exact ⟨h0, h1⟩
      | succ j => exact ⟨(hreg j).1, (hreg j).2.trans h1⟩

/-- **The volume of the simplex of levels.**  The decreasing sequences of `d` levels strictly
between `0` and `h` form a set of volume `h ^ d / d!`. -/
theorem volume_levelSimplex (d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    volume (levelSimplex d h) = ENNReal.ofReal (h ^ d / d.factorial) := by
  induction d generalizing h with
  | zero =>
    have huniv : levelSimplex 0 h = univ := by
      ext τ
      simp only [levelSimplex, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨Subsingleton.strictAnti τ, fun j => j.elim0⟩
    rw [huniv, volume_pi, Measure.pi_of_empty, Measure.dirac_apply_of_mem (mem_univ _)]
    simp
  | succ d ih =>
    have hRm : MeasurableSet
        {p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1 < h ∧ p.2 ∈ levelSimplex d p.1} := by
      have hset : {p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1 < h ∧ p.2 ∈ levelSimplex d p.1} =
          {p : ℝ × (Fin d → ℝ) | 0 < p.1} ∩ {p : ℝ × (Fin d → ℝ) | p.1 < h} ∩
            ((⋂ i, ⋂ j, {p : ℝ × (Fin d → ℝ) | i < j → p.2 j < p.2 i}) ∩
              ⋂ j, {p : ℝ × (Fin d → ℝ) | 0 < p.2 j ∧ p.2 j < p.1}) := by
        ext p
        simp only [levelSimplex, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
        exact ⟨fun hp => ⟨⟨hp.1, hp.2.1⟩, fun i j hij => hp.2.2.1 hij, hp.2.2.2⟩,
          fun hp => ⟨hp.1.1, hp.1.2, fun i j hij => hp.2.1 i j hij, hp.2.2⟩⟩
      rw [hset]
      have m1 : Measurable fun p : ℝ × (Fin d → ℝ) => p.1 := measurable_fst
      have m2 : ∀ j, Measurable fun p : ℝ × (Fin d → ℝ) => p.2 j := fun j =>
        (measurable_pi_apply j).comp measurable_snd
      refine ((measurableSet_lt measurable_const m1).inter
        (measurableSet_lt m1 measurable_const)).inter
        ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
          (MeasurableSet.iInter fun j => ?_))
      · by_cases hij : i < j
        · simp only [hij, forall_true_left]
          exact measurableSet_lt (m2 j) (m2 i)
        · simp only [hij, false_imp_iff, Set.ofPred_true]
          exact MeasurableSet.univ
      · exact (measurableSet_lt measurable_const (m2 j)).inter (measurableSet_lt (m2 j) m1)
    have hpre : levelSimplex (d + 1) h = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹'
        {p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1 < h ∧ p.2 ∈ levelSimplex d p.1} := by
      ext τ
      rw [mem_levelSimplex_succ]
      rfl
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹'
        {p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1 < h ∧ p.2 ∈ levelSimplex d p.1}) =
        (Ioo (0 : ℝ) h).indicator (fun t => ENNReal.ofReal (t ^ d / d.factorial)) t := by
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) h
      · rw [Set.indicator_of_mem ht, ← ih ht.1.le]
        congr 1
        ext σ
        simp only [mem_preimage, Set.mem_ofPred_eq, ht.1, ht.2, true_and]
      · rw [Set.indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹'
            {p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1 < h ∧ p.2 ∈ levelSimplex d p.1} = ∅ := by
          ext σ
          simp only [mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, -⟩
          exact ht ⟨h1, h2⟩
        rw [hempty, measure_empty]
    have hint : IntegrableOn (fun t : ℝ => t ^ d / d.factorial) (Ioo 0 h) :=
      ((continuous_id.pow d).div_const _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hpre, (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_apply hRm]
    simp only [hslice]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        div_nonneg (pow_nonneg ht.1.le d) (Nat.cast_nonneg _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh]
    congr 1
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.factorial_succ,
      zero_pow (Nat.succ_ne_zero d), sub_zero]
    push_cast
    field_simp

/-- The integral of a constant over the decreasing sequences of `d` levels strictly between
`0` and `h`. -/
theorem setIntegral_levelSimplex_const (d : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℂ) :
    ∫ _ in levelSimplex d h, c = ((h ^ d / d.factorial : ℝ) : ℂ) * c := by
  rw [setIntegral_const, Complex.real_smul, Measure.real, volume_levelSimplex d hh,
    ENNReal.toReal_ofReal (by positivity)]

end Kontsevich

end
