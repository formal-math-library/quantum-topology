/-
Iterated integrals of integrable densities with a parameter.
-/
import Mathlib.Data.List.Range
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Iterated integrals

Each index has a space with an integrable density and a parameter whose level sets do not meet the
density.  The integral of a list over an interval runs over a point of the space of each entry, the
parameters increasing along the list inside the interval.  It is continuous in both ends and splits
at an inner point as the sum over the splittings of the list.

## Main definitions

* `Jacobi.Strands.iterated`: the integral of a list over an interval.

## Main results

* `Jacobi.Strands.continuous_iterated`
* `Jacobi.Strands.iterated_split`
* `Jacobi.Strands.eq_zero_of_additive_of_le_sq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]

/-- The integral of a list over the interval `(a, b)`, the head having the least parameter. -/
def iterated (g π : ∀ i, X i → ℝ) : List ι → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | i :: L, a, b => ∫ x in {x | π i x ∈ Ioo a b}, g i x * iterated g π L (π i x) b

/-- Integrable densities whose parameters have negligible level sets. -/
structure IsDensityFamily (g π : ∀ i, X i → ℝ) : Prop where
  integrable : ∀ i, Integrable (g i)
  measurable : ∀ i, Measurable (π i)
  level : ∀ i (c : ℝ), ∀ᵐ x, π i x = c → g i x = 0

variable {g π : ∀ i, X i → ℝ}

theorem iterated_nil (a b : ℝ) : iterated g π [] a b = 1 := rfl

theorem iterated_cons_eq_indicator (h : IsDensityFamily g π) (i : ι) (L : List ι) (a b : ℝ) :
    iterated g π (i :: L) a b =
      ∫ x, {x | π i x ∈ Ioo a b}.indicator (fun x => g i x * iterated g π L (π i x) b) x := by
  exact (integral_indicator (h.measurable i measurableSet_Ioo)).symm

/-- The empty interval gives zero. -/
theorem iterated_cons_eq_zero (i : ι) (L : List ι) {a b : ℝ} (hab : b ≤ a) :
    iterated g π (i :: L) a b = 0 := by
  rw [iterated, Ioo_eq_empty hab.not_gt]
  simp

/-- The product of the total masses bounds the integral. -/
theorem abs_iterated_le (h : IsDensityFamily g π) (L : List ι) (a b : ℝ) :
    |iterated g π L a b| ≤ (L.map fun i => ∫ x, |g i x|).prod := by
  induction L generalizing a with
  | nil => simp [iterated]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ← integral_mul_const, iterated_cons_eq_indicator h,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.integrable i).abs.mul_const _) (ae_of_all _ fun x => ?_)
    refine (norm_indicator_le_norm_self _ x).trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)

/-- The integral is continuous in the ends. -/
theorem continuous_iterated (h : IsDensityFamily g π) (L : List ι) :
    Continuous fun q : ℝ × ℝ => iterated g π L q.1 q.2 := by
  induction L with
  | nil => simpa [iterated] using continuous_const
  | cons i L ih =>
    simp only [iterated_cons_eq_indicator h]
    refine continuous_iff_continuousAt.2 fun q₀ => continuousAt_of_dominated
      (bound := fun x => |g i x| * (L.map fun j => ∫ y, |g j y|).prod) ?_ ?_
      ((h.integrable i).abs.mul_const _) ?_
    · refine Eventually.of_forall fun q => AEStronglyMeasurable.indicator
        ((h.integrable i).1.mul ?_) (h.measurable i measurableSet_Ioo)
      exact ((ih.comp (continuous_id.prodMk continuous_const)).measurable.comp
        (h.measurable i)).aestronglyMeasurable
    · refine Eventually.of_forall fun q => ae_of_all _ fun x => ?_
      refine (norm_indicator_le_norm_self _ x).trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_iterated_le h L _ _) (abs_nonneg _)
    · filter_upwards [h.level i q₀.1, h.level i q₀.2] with x h1 h2
      by_cases hg : g i x = 0
      · simp only [indicator_apply, hg, zero_mul, ite_self]
        exact continuousAt_const
      have hc : ContinuousAt (fun q : ℝ × ℝ => g i x * iterated g π L (π i x) q.2) q₀ :=
        (continuous_const.mul (ih.comp (continuous_const.prodMk continuous_snd))).continuousAt
      by_cases hx : π i x ∈ Ioo q₀.1 q₀.2
      · refine hc.congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually_lt_const hx.1,
          continuous_snd.continuousAt.eventually_const_lt hx.2] with q e1 e2
        rw [indicator_of_mem (show x ∈ {x | π i x ∈ Ioo q.1 q.2} from ⟨e1, e2⟩)]
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) q₀).congr ?_
        have hne1 : π i x ≠ q₀.1 := fun e => hg (h1 e)
        have hne2 : π i x ≠ q₀.2 := fun e => hg (h2 e)
        rcases not_and_or.1 hx with e | e
        · filter_upwards [continuous_fst.continuousAt.eventually_const_lt
            (lt_of_le_of_ne (not_lt.1 e) hne1)] with q e1
          rw [indicator_of_notMem]
          exact fun hm => e1.not_gt hm.1
        · filter_upwards [continuous_snd.continuousAt.eventually_lt_const
            (lt_of_le_of_ne (not_lt.1 e) (Ne.symm hne2))] with q e1
          rw [indicator_of_notMem]
          exact fun hm => e1.not_gt hm.2

/-- The integrand of one step is integrable. -/
theorem integrable_step (h : IsDensityFamily g π) (i : ι) (L : List ι) (b : ℝ) :
    Integrable fun x => g i x * iterated g π L (π i x) b :=
  (h.integrable i).mul_bdd (c := (L.map fun j => ∫ y, |g j y|).prod)
    (((continuous_iterated h L).comp (continuous_id.prodMk continuous_const)).measurable.comp
      (h.measurable i)).aestronglyMeasurable
    (ae_of_all _ fun _ => abs_iterated_le h L _ _)

/-- **Splitting at an inner point.** -/
theorem iterated_split (h : IsDensityFamily g π) (L : List ι) {a c b : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) : iterated g π L a b =
      ∑ j ∈ Finset.range (L.length + 1),
        iterated g π (L.take j) a c * iterated g π (L.drop j) c b := by
  induction L generalizing a with
  | nil => simp [iterated]
  | cons i L ih =>
    have hmc : ∀ u v, MeasurableSet {x | π i x ∈ Ioo u v} :=
      fun u v => h.measurable i measurableSet_Ioo
    have hsum : iterated g π (i :: L) a b =
        (∫ x in {x | π i x ∈ Ioo a c}, g i x * iterated g π L (π i x) b) +
          ∫ x in {x | π i x ∈ Ioo c b}, g i x * iterated g π L (π i x) b := by
      rw [iterated, ← integral_indicator (hmc _ _), ← integral_indicator (hmc _ _),
        ← integral_indicator (hmc _ _), ← integral_add
          ((integrable_step h i L b).indicator (hmc _ _))
          ((integrable_step h i L b).indicator (hmc _ _))]
      refine integral_congr_ae ?_
      filter_upwards [h.level i c] with x hx
      simp only [indicator_apply, mem_ofPred_eq, mem_Ioo]
      by_cases e : π i x = c
      · simp [hx e]
      rcases lt_or_gt_of_ne e with e | e
      · simp [e, e.not_gt, lt_of_lt_of_le e hcb]
      · simp [e, e.not_gt, lt_of_le_of_lt hac e]
    rw [hsum, List.length_cons, Finset.sum_range_succ' _ (L.length + 1), List.take_zero,
      List.drop_zero, iterated_nil, one_mul]
    congr 1
    simp only [List.take_succ_cons, List.drop_succ_cons]
    calc ∫ x in {x | π i x ∈ Ioo a c}, g i x * iterated g π L (π i x) b
        = ∫ x in {x | π i x ∈ Ioo a c}, ∑ j ∈ Finset.range (L.length + 1),
            g i x * iterated g π (L.take j) (π i x) c * iterated g π (L.drop j) c b := by
          refine setIntegral_congr_fun (hmc _ _) fun x hx => ?_
          rw [ih hx.2.le, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [integral_finsetSum _ fun j _ =>
            ((integrable_step h i (L.take j) c).mul_const _).integrableOn]
          exact Finset.sum_congr rfl fun j _ => by rw [iterated, integral_mul_const]

/-- The absolute values form a family of densities. -/
theorem IsDensityFamily.abs (h : IsDensityFamily g π) :
    IsDensityFamily (fun i x => |g i x|) π where
  integrable i := (h.integrable i).abs
  measurable := h.measurable
  level i c := by
    filter_upwards [h.level i c] with x hx e
    simp [hx e]

/-- The mass of an index over an interval. -/
def intervalMass (g π : ∀ i, X i → ℝ) (i : ι) (a b : ℝ) : ℝ :=
  iterated (fun i x => |g i x|) π [i] a b

theorem intervalMass_nonneg (i : ι) (a b : ℝ) : 0 ≤ intervalMass g π i a b :=
  integral_nonneg fun x => by simp [iterated]

/-- The mass over consecutive intervals adds. -/
theorem intervalMass_add (h : IsDensityFamily g π) (i : ι) {a c b : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) :
    intervalMass g π i a c + intervalMass g π i c b = intervalMass g π i a b := by
  rw [intervalMass, intervalMass, intervalMass, iterated_split h.abs [i] hac hcb]
  simp [Finset.sum_range_succ, iterated_nil, add_comm]

theorem continuous_intervalMass (h : IsDensityFamily g π) (i : ι) :
    Continuous fun q : ℝ × ℝ => intervalMass g π i q.1 q.2 :=
  continuous_iterated h.abs [i]

/-- The product of the masses bounds the integral. -/
theorem abs_iterated_le_intervalMass (h : IsDensityFamily g π) (L : List ι) (a b : ℝ) :
    |iterated g π L a b| ≤ (L.map fun i => intervalMass g π i a b).prod := by
  induction L generalizing a with
  | nil => simp [iterated]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, intervalMass, iterated, iterated, ← integral_mul_const]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ?_ ?_
    · simp only [iterated_nil, mul_one]
      exact ((h.integrable i).abs.mul_const _).integrableOn
    refine (ae_restrict_mem (h.measurable i measurableSet_Ioo)).mono fun x hx => ?_
    rw [iterated_nil, mul_one, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((ih _).trans ?_) (abs_nonneg _)
    exact List.prod_map_le_prod_map₀ _ _ (fun j _ => intervalMass_nonneg j _ _) fun j _ => by
      rw [← intervalMass_add h j hx.1.le hx.2.le]
      exact le_add_of_nonneg_left (intervalMass_nonneg j _ _)

/-- **A function of intervals that adds and is at most quadratic in a continuous mass is zero.** -/
theorem eq_zero_of_additive_of_le_sq {D M : ℝ → ℝ → ℝ} {C : ℝ}
    (hD : ∀ a c b, a ≤ c → c ≤ b → D a b = D a c + D c b)
    (hM : ∀ a c b, a ≤ c → c ≤ b → M a b = M a c + M c b)
    (hpos : ∀ a b, a ≤ b → 0 ≤ M a b) (hcont : ∀ a, Continuous (M a))
    (hle : ∀ a b, a ≤ b → |D a b| ≤ C * M a b ^ 2) {a b : ℝ} (hab : a ≤ b) : D a b = 0 := by
  have key : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b → |D a b| ≤ C * M a b ^ 2 / (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hle
    | succ k ih =>
      intro a b hab
      have haa : M a a = 0 := by linarith [hM a a a le_rfl le_rfl]
      have hm := hpos a b hab
      obtain ⟨c, hc, hcm⟩ : ∃ c ∈ Icc a b, M a c = M a b / ((k : ℝ) + 2) := by
        refine intermediate_value_Icc hab (hcont a).continuousOn ⟨?_, ?_⟩
        · rw [haa]; positivity
        · exact div_le_self hm (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hrest : M c b = M a b * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        rw [eq_sub_of_add_eq' (hM a c b hc.1 hc.2).symm, hcm]
        field_simp
        ring
      rw [hD a c b hc.1 hc.2]
      refine (abs_add_le _ _).trans ((add_le_add (hle a c hc.1) (ih c b hc.2)).trans_eq ?_)
      rw [hcm, hrest]
      push_cast
      field_simp
      ring
  refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (C * M a b ^ 2) |>.comp (tendsto_add_atTop_nat 1))
    fun k => by simpa using key k a b hab

end Jacobi.Strands

end
