/-
The integral of the gain of a tree over the configurations.
-/
import Canon.Lemmas.Jacobi.Universality.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrating the gain of a tree

The gain divided by the volume is a product of one factor for each vertex, which depends on the
position of the vertex, of its predecessor and of the double points only.  Integrating the
vertices in the reverse order, each contributes at most a multiple of `1 + |log r|`: in space the
factor is radial and on the circle it is radial about finitely many centres.

## Main results

* `Jacobi.Universality.lintegral_gain_le`: the integral of the gain over the volume.
* `Jacobi.Universality.exists_integrableOn_of_gain`: a function bounded by the gain over the
  volume is integrable, with an integral of logarithmic growth.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace Jacobi.Universality

/-- The factor of one vertex in the gain. -/
def gainFactor (r β w : ℝ) : ℝ :=
  (min 1 (w / r) * min 1 w⁻¹) ^ β

lemma min_mul_min_nonneg {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    0 ≤ min 1 (w / r) * min 1 w⁻¹ :=
  mul_nonneg (le_min zero_le_one (div_nonneg hw hr.le)) (le_min zero_le_one (inv_nonneg.2 hw))

lemma gainFactor_nonneg {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (β : ℝ) : 0 ≤ gainFactor r β w :=
  Real.rpow_nonneg (min_mul_min_nonneg hr hw) β

lemma gainFactor_le_one {r w β : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hβ : 0 ≤ β) :
    gainFactor r β w ≤ 1 :=
  Real.rpow_le_one (min_mul_min_nonneg hr hw)
    (mul_le_one₀ (min_le_left _ _) (le_min zero_le_one (inv_nonneg.2 hw)) (min_le_left _ _)) hβ

lemma measurable_gainFactor (r β : ℝ) : Measurable (gainFactor r β) :=
  ((measurable_const.min (measurable_id.div_const r)).mul
    (measurable_const.min measurable_inv)).pow_const β

/-! ### The radial integrals -/

/-- The factor divided by the distance is integrable on the half-line. -/
theorem integrableOn_gainFactor_div {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 < β) :
    IntegrableOn (fun w => gainFactor r β w / w) (Ioi 0) ∧
      ∫ w in Ioi 0, gainFactor r β w / w ≤ 2 / β + |Real.log r| := by
  set f := fun w => gainFactor r β w / w with hf
  have hm : Measurable f := (measurable_gainFactor r β).div measurable_id
  have hmin : ∀ w, 0 < w → 0 ≤ min 1 (w / r) ∧ 0 ≤ min 1 w⁻¹ := fun w hw =>
    ⟨le_min zero_le_one (by positivity), le_min zero_le_one (by positivity)⟩
  have piece : ∀ (u : Set ℝ) (b : ℝ → ℝ) (c : ℝ), MeasurableSet u → u ⊆ Ioi 0 →
      IntegrableOn b u → (∀ w ∈ u, f w ≤ b w) → ∫ w in u, b w ≤ c →
      IntegrableOn f u ∧ ∫ w in u, f w ≤ c := fun u b c hu hu0 hb hfb hc => by
    have hi : IntegrableOn f u := by
      refine hb.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem hu fun w hw => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (gainFactor_nonneg hr (hu0 hw).le β) (hu0 hw).le)]
      exact hfb w hw
    exact ⟨hi, (setIntegral_mono_on hi hb hu hfb).trans hc⟩
  obtain ⟨i₁, b₁⟩ := piece (Ioc 0 r) (fun w => r ^ (-β) * w ^ (β - 1)) (1 / β) measurableSet_Ioc
    (fun w hw => hw.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
    (fun w hw => by
      obtain ⟨h1, h2⟩ := hmin w hw.1
      calc f w ≤ (w / r) ^ β / w := div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (mul_nonneg h1 h2)
              ((mul_le_of_le_one_right h1 (min_le_left _ _)).trans (min_le_right _ _)) hβ.le)
            hw.1.le
        _ = r ^ (-β) * w ^ (β - 1) := by
          rw [Real.div_rpow hw.1.le hr.le, Real.rpow_neg hr.le, Real.rpow_sub hw.1,
            Real.rpow_one]
          field_simp)
    (le_of_eq (by
      rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero,
        Real.rpow_neg hr.le]
      field_simp))
  obtain ⟨i₂, b₂⟩ := piece (Ioc r 1) (fun w => w⁻¹) |Real.log r| measurableSet_Ioc
    (fun w hw => hr.trans hw.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr1).1
      (intervalIntegral.intervalIntegrable_inv
        (fun w hw => ne_of_gt (hr.trans_le (by rw [uIcc_of_le hr1] at hw; exact hw.1)))
        continuousOn_id))
    (fun w hw => by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (gainFactor_le_one hr (hr.trans hw.1).le hβ.le)
        (hr.trans hw.1).le)
    (le_of_eq (by
      rw [← intervalIntegral.integral_of_le hr1, integral_inv (fun h => by
        rw [uIcc_of_le hr1] at h; exact absurd h.1 (not_le.2 hr)),
        Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub,
        abs_of_nonpos (Real.log_nonpos hr.le hr1)]))
  obtain ⟨i₃, b₃⟩ := piece (Ioi 1) (fun w => w ^ (-β - 1)) (1 / β) measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    (fun w hw => by
      have hw0 : 0 < w := zero_lt_one.trans hw
      obtain ⟨h1, h2⟩ := hmin w hw0
      calc f w ≤ w⁻¹ ^ β / w := div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (mul_nonneg h1 h2)
              ((mul_le_of_le_one_left h2 (min_le_left _ _)).trans (min_le_right _ _)) hβ.le)
            hw0.le
        _ = w ^ (-β - 1) := by
          rw [Real.inv_rpow hw0.le, Real.rpow_sub hw0, Real.rpow_neg hw0.le, Real.rpow_one])
    (le_of_eq (by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -β - 1 + 1 = -β by ring, neg_div_neg_eq]))
  have h12 : IntegrableOn f (Ioc 0 1) := Ioc_union_Ioc_eq_Ioc hr.le hr1 ▸ i₁.union i₂
  refine ⟨Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ) ▸ h12.union i₃, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h12 i₃,
    ← Ioc_union_Ioc_eq_Ioc hr.le hr1,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i₁ i₂]
  linarith [show 2 / β = 1 / β + 1 / β by ring]

/-- The radial factor of a vertex in a space of dimension `d`. -/
def radialFactor (r β : ℝ) (d : ℕ) (w : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gainFactor r β w / w ^ d)

lemma measurable_radialFactor (r β : ℝ) (d : ℕ) : Measurable (radialFactor r β d) :=
  ((measurable_gainFactor r β).div (measurable_id.pow_const d)).ennreal_ofReal

/-- **The radial integral**: logarithmic in `r`. -/
theorem lintegral_radialFactor_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 < β) :
    ∫⁻ z, radialFactor r β (Module.finrank ℝ E) ‖z‖ ∂μ ≤
      ENNReal.ofReal (Module.finrank ℝ E * μ.real (Metric.ball 0 1) *
        ((2 / β + 1) * (1 + |Real.log r|))) := by
  set d := Module.finrank ℝ E
  obtain ⟨hi, hb⟩ := integrableOn_gainFactor_div hr hr1 hβ
  have hd : 0 < d := Module.finrank_pos
  have he : ∀ y ∈ Ioi (0 : ℝ),
      gainFactor r β y / y = y ^ (d - 1) • (gainFactor r β y / y ^ d) := fun y hy => by
    have hy' : (y : ℝ) ≠ 0 := ne_of_gt hy
    rw [smul_eq_mul, show y ^ d = y ^ (d - 1) * y by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp
  have hint : Integrable (fun z : E => gainFactor r β ‖z‖ / ‖z‖ ^ d) μ :=
    (integrable_fun_norm_addHaar μ (f := fun w => gainFactor r β w / w ^ d)).2
      (hi.congr_fun he measurableSet_Ioi)
  unfold radialFactor
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => div_nonneg (gainFactor_nonneg hr (norm_nonneg _) _) (by positivity)),
    integral_fun_norm_addHaar μ fun w => gainFactor r β w / w ^ d,
    ← setIntegral_congr_fun measurableSet_Ioi he, nsmul_eq_mul, smul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb.trans ?_) measureReal_nonneg)
    (Nat.cast_nonneg _)
  nlinarith [abs_nonneg (Real.log r), (by positivity : (0 : ℝ) < 2 / β)]

/-! ### Integrals on the circle of parameters -/

/-- A function of the distance from a point of the circle integrates to at most three integrals
over the line. -/
theorem lintegral_circleDist_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) (a : ℝ) :
    ∫⁻ θ in Ico 0 (2 * Real.pi), F (circleDist θ a) ≤ 3 * ∫⁻ x, F |x| := by
  have hp := Real.two_pi_pos
  obtain ⟨a', ha', hc⟩ : ∃ a' ∈ Ico 0 (2 * Real.pi), ((a : ℝ) : AddCircle (2 * Real.pi)) = a' := by
    refine ⟨toIcoMod hp 0 a, by simpa using toIcoMod_mem_Ico hp 0 a, ?_⟩
    rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
  have hle : ∀ θ ∈ Ico 0 (2 * Real.pi), F (circleDist θ a) ≤
      ∑ k ∈ Finset.Icc (-1 : ℤ) 1, F |θ - a' - k * (2 * Real.pi)| := by
    intro θ hθ
    have hd : circleDist θ a = ‖((θ - a' : ℝ) : AddCircle (2 * Real.pi))‖ := by
      rw [circleDist, AddCircle.coe_sub, hc, ← AddCircle.coe_sub]
    rw [hd, AddCircle.norm_eq]
    refine Finset.single_le_sum (f := fun k : ℤ => F |θ - a' - k * (2 * Real.pi)|)
      (fun _ _ => zero_le) (Finset.mem_Icc.2 ?_)
    set x := (2 * Real.pi)⁻¹ * (θ - a') with hx
    have hx1 : |x| < 1 := by
      rw [hx, abs_mul, abs_inv, abs_of_pos hp, inv_mul_lt_one₀ hp, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, ha'.1, ha'.2]
    have hr2 := abs_sub_round x
    rw [abs_le] at hr2
    rw [abs_lt] at hx1
    have hA : ((-2 : ℤ) : ℝ) < round x := by push_cast; linarith [hr2.2, hx1.1]
    have hB : (round x : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [hr2.1, hx1.2]
    have hA' := Int.cast_lt.1 hA
    have hB' := Int.cast_lt.1 hB
    omega
  refine (setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ hle)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [lintegral_finsetSum (f := fun (k : ℤ) θ => F |θ - a' - k * (2 * Real.pi)|) _
    fun k _ => hF.comp (by fun_prop)]
  have h : ∀ k : ℤ, ∫⁻ θ, F |θ - a' - k * (2 * Real.pi)| = ∫⁻ x, F |x| := fun k => by
    rw [← lintegral_sub_right_eq_self (fun x => F |x|) (a' + k * (2 * Real.pi))]
    simp only [sub_add_eq_sub_sub]
  simp [h, Finset.sum_const]

/-- The factor at the distance `|x|` raised by `r`. -/
lemma radialFactor_add_le {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (x : ℝ) :
    radialFactor r β 1 (r + |x|) ≤
      radialFactor r β 1 |x| + (Ioo (-r) r).indicator (fun _ => ENNReal.ofReal r⁻¹) x := by
  unfold radialFactor
  simp only [pow_one]
  by_cases h : |x| < r
  · rw [indicator_of_mem (show x ∈ Ioo (-r) r from abs_lt.1 h)]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← one_div]
    exact div_le_div₀ zero_le_one (gainFactor_le_one hr (by positivity) hβ.le) hr
      (by linarith [abs_nonneg x])
  · rw [indicator_of_notMem (show x ∉ Ioo (-r) r from fun hm => h (abs_lt.2 hm)), add_zero]
    rw [not_lt] at h
    have hx : 0 < |x| := hr.trans_le h
    have e : ∀ w, r ≤ w → gainFactor r β w = (min 1 w⁻¹) ^ β := fun w hw => by
      rw [gainFactor, min_eq_left ((one_le_div hr).2 hw), one_mul]
    rw [e _ h, e _ (le_add_of_nonneg_right (abs_nonneg x))]
    refine ENNReal.ofReal_le_ofReal (div_le_div₀
      (Real.rpow_nonneg (le_min zero_le_one (by positivity)) _) (Real.rpow_le_rpow
        (le_min zero_le_one (by positivity)) (min_le_min le_rfl ?_) hβ.le) hx
      (le_add_of_nonneg_left hr.le))
    exact inv_anti₀ hx (le_add_of_nonneg_left hr.le)

lemma lintegral_radialFactor_real_le {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 < β) :
    ∫⁻ x : ℝ, radialFactor r β 1 |x| ≤
      ENNReal.ofReal (2 * ((2 / β + 1) * (1 + |Real.log r|))) := by
  simpa [Module.finrank_self, Real.ball_eq_Ioo, Real.norm_eq_abs, one_add_one_eq_two] using
    lintegral_radialFactor_le ℝ (volume : Measure ℝ) hr hr1 hβ

lemma lintegral_radialFactor_add_le {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 < β) :
    ∫⁻ x : ℝ, radialFactor r β 1 (r + |x|) ≤
      ENNReal.ofReal ((2 * (2 / β + 1) + 2) * (1 + |Real.log r|)) := by
  refine (lintegral_mono (radialFactor_add_le hr hβ)).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  refine (add_le_add (lintegral_radialFactor_real_le hr hr1 hβ) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← ENNReal.ofReal_add (by positivity)
    (by rw [sub_neg_eq_add]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show r⁻¹ * (r - -r) = 2 by field_simp; ring]
  nlinarith [abs_nonneg (Real.log r)]

/-- The scale of a parameter is that of one of the points or of none. -/
lemma scaleAt_cases (P : Finset ℝ) (r θ : ℝ) :
    scaleAt P r θ = r + Real.pi ∨ ∃ a ∈ P, scaleAt P r θ = r + circleDist θ a := by
  induction P using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a Q ha ih =>
    rw [scaleAt, Finset.fold_insert ha]
    rcases min_choice (circleDist θ a) (Q.fold min Real.pi (circleDist θ)) with e | e <;> rw [e]
    · exact Or.inr ⟨a, Finset.mem_insert_self _ _, rfl⟩
    · exact ih.imp id fun ⟨b, hb, h⟩ => ⟨b, Finset.mem_insert_of_mem hb, h⟩

lemma continuous_scaleAt (P : Finset ℝ) (r : ℝ) : Continuous (scaleAt P r) := by
  unfold scaleAt
  induction P using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_const
  | insert a Q ha ih =>
    have e : (fun θ => r + (insert a Q).fold min Real.pi (circleDist θ)) =
        fun θ => min (r + circleDist θ a) (r + Q.fold min Real.pi (circleDist θ)) := by
      funext θ
      rw [Finset.fold_insert ha, min_add_add_left]
    rw [e]
    exact (continuous_const.add (continuous_circleDist a)).min ih

lemma scaleAt_pos (P : Finset ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) : 0 < scaleAt P r θ := by
  rcases scaleAt_cases P r θ with h | ⟨a, -, h⟩ <;> rw [h]
  · positivity
  · exact add_pos_of_pos_of_nonneg hr (norm_nonneg _)

/-- The constant of a leg with `m` double points. -/
def legConst (β : ℝ) (m : ℕ) : ℝ :=
  3 * (2 * (2 / β + 1)) + 2 + m * (3 * (2 * (2 / β + 1) + 2))

/-- **The integral of the factor of a leg**, at the scale or at the smaller of the scale and the
distance from a given parameter. -/
theorem lintegral_leg_le {P : Finset ℝ} {m : ℕ} (hm : P.card ≤ m) {r β : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hβ : 0 < β) (b : ℝ) :
    ∫⁻ θ in Ico 0 (2 * Real.pi),
        (radialFactor r β 1 (circleDist θ b) + radialFactor r β 1 (scaleAt P r θ)) ≤
      ENNReal.ofReal (legConst β m * (1 + |Real.log r|)) := by
  set L := 1 + |Real.log r|
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hc : (0 : ℝ) < 2 / β + 1 := by positivity
  have hd : ∀ a : ℝ, Measurable fun θ => radialFactor r β 1 (circleDist θ a) := fun a =>
    (measurable_radialFactor r β 1).comp (continuous_circleDist a).measurable
  have hd' : ∀ a : ℝ, Measurable fun θ => radialFactor r β 1 (r + circleDist θ a) := fun a =>
    (measurable_radialFactor r β 1).comp
      (continuous_const.add (continuous_circleDist a)).measurable
  have hscale : ∀ θ, radialFactor r β 1 (scaleAt P r θ) ≤
      ENNReal.ofReal Real.pi⁻¹ + ∑ a ∈ P, radialFactor r β 1 (r + circleDist θ a) := by
    intro θ
    rcases scaleAt_cases P r θ with h | ⟨a, ha, h⟩ <;> rw [h]
    · refine le_add_right ?_
      unfold radialFactor
      rw [pow_one, ← one_div Real.pi]
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ zero_le_one
        (gainFactor_le_one hr (by positivity) hβ.le) Real.pi_pos (le_add_of_nonneg_left hr.le))
    · exact le_add_left (Finset.single_le_sum
        (f := fun a => radialFactor r β 1 (r + circleDist θ a)) (fun _ _ => zero_le) ha)
  rw [lintegral_add_left (hd b)]
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  have hfirst : ∫⁻ θ in Ico 0 (2 * Real.pi), radialFactor r β 1 (circleDist θ b) ≤
      ENNReal.ofReal (3 * (2 * ((2 / β + 1) * L))) := by
    refine (lintegral_circleDist_le (measurable_radialFactor r β 1) b).trans ?_
    rw [h3, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul' le_rfl (lintegral_radialFactor_real_le hr hr1 hβ)
  have hsecond : ∫⁻ θ in Ico 0 (2 * Real.pi), radialFactor r β 1 (scaleAt P r θ) ≤
      ENNReal.ofReal (2 + m * (3 * ((2 * (2 / β + 1) + 2) * L))) := by
    refine (lintegral_mono hscale).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ico,
      lintegral_finsetSum _ fun a _ => hd' a, ← ENNReal.ofReal_mul (by positivity)]
    refine (add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      (lintegral_circleDist_le ((measurable_radialFactor r β 1).comp (measurable_const_add r))
        a).trans (mul_le_mul' le_rfl (lintegral_radialFactor_add_le hr hr1 hβ))).trans
      (nsmul_le_nsmul_left zero_le hm))).trans (le_of_eq ?_)
    rw [h3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.ofReal_nsmul,
      ← ENNReal.ofReal_add (by rw [sub_zero]; positivity) (by positivity), nsmul_eq_mul, sub_zero,
      show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp]
  refine (add_le_add hfirst hsecond).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold legConst
  nlinarith

/-! ### Iterated integrals along a rank -/

/-- Factors each of which depends on variables of at most its rank, and integrates in its own
variable to at most `B`, have a product of integral at most the power of `B`. -/
theorem lintegral_prod_le_pow {δ X : Type*} [Fintype δ] [DecidableEq δ] [MeasurableSpace X]
    [Nonempty X] (μ : δ → Measure X) [∀ i, SigmaFinite (μ i)] (rank : δ → ℕ)
    (hrank : Function.Injective rank) (f : δ → (δ → X) → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hdep : ∀ i x y, (∀ j, rank j ≤ rank i → x j = y j) → f i x = f i y) (B : ℝ≥0∞)
    (hB : ∀ i x, ∫⁻ a, f i (Function.update x i a) ∂μ i ≤ B) :
    ∫⁻ x, ∏ i, f i x ∂Measure.pi μ ≤ B ^ Fintype.card δ := by
  have key : ∀ A : Finset δ, ∀ x, (∫⋯∫⁻_A, (fun y => ∏ i ∈ A, f i y) ∂μ) x ≤ B ^ A.card := by
    intro A
    induction A using Finset.induction_on_max_value rank with
    | empty => intro x; simp
    | insert a A ha hmax ih =>
      intro x
      have hm : ∀ S : Finset δ, Measurable fun y => ∏ i ∈ S, f i y := fun S =>
        Finset.measurable_prod _ fun i _ => hf i
      rw [lmarginal_insert' _ (hm _) ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
      have hstep : (fun y => ∫⁻ b, ∏ i ∈ insert a A, f i (Function.update y a b) ∂μ a) ≤
          fun y => B * ∏ i ∈ A, f i y := fun y => by
        have hc : ∀ b, ∏ i ∈ A, f i (Function.update y a b) = ∏ i ∈ A, f i y := fun b =>
          Finset.prod_congr rfl fun i hi => hdep i _ _ fun j hj => by
            refine Function.update_of_ne ?_ _ _
            rintro rfl
            exact ha (hrank (le_antisymm hj (hmax i hi)) ▸ hi)
        simp only [Finset.prod_insert ha, hc]
        rw [lintegral_mul_const _
          (show Measurable fun b => f a (Function.update y a b) from
            (hf a).comp (measurable_update y))]
        exact mul_le_mul' (hB a y) le_rfl
      refine (lmarginal_mono hstep x).trans (le_of_eq_of_le ?_ (mul_le_mul' le_rfl (ih x)))
      unfold lmarginal
      exact lintegral_const_mul B ((hm A).comp measurable_updateFinset)
  rcases isEmpty_or_nonempty δ with hδ | hδ
  · simp [lintegral_unique]
  · rw [lintegral_eq_lmarginal_univ (Classical.arbitrary _)]
    exact key Finset.univ _

/-! ### The integral of the gain -/

namespace Tree

variable {t s : ℕ} (S : Tree t s)

lemma finite : Finite (Tree t s) :=
  Finite.of_injective (fun S : Tree t s => (S.order, S.par)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

lemma weight_nonneg (γ : ℝ → Space) (P : Finset ℝ) {r : ℝ} (hr : 0 < r)
    (c : (Fin s → ℝ) × (Fin t → Space)) (v : Fin t ⊕ Fin s) : 0 ≤ S.weight γ P r c v := by
  rcases v with v | l
  · exact norm_nonneg _
  · simp only [weight]
    split_ifs
    · exact (scaleAt_pos P hr _).le
    · exact le_min (norm_nonneg _) (scaleAt_pos P hr _).le

lemma measurable_weight {γ : ℝ → Space} (hγ : Continuous γ) (P : Finset ℝ) (r : ℝ)
    (v : Fin t ⊕ Fin s) : Measurable fun c => S.weight γ P r c v := by
  rcases v with v | l
  · refine (Continuous.norm (Continuous.sub (by fun_prop) ?_)).measurable
    rcases S.parent (Sum.inl v) with w | w
    · exact (continuous_apply w).comp continuous_snd
    · exact hγ.comp ((continuous_apply w).comp continuous_fst)
  · have hd : Continuous fun z : ℝ × ℝ => circleDist z.1 z.2 :=
      ((AddCircle.continuous_mk' _).comp (continuous_fst.sub continuous_snd)).norm
    have hu : Continuous fun c : (Fin s → ℝ) × (Fin t → Space) => c.1 l :=
      (continuous_apply l).comp continuous_fst
    simp only [weight]
    split_ifs
    · exact ((continuous_scaleAt P r).comp hu).measurable
    · refine (Continuous.min (hd.comp (hu.prodMk ?_)) ((continuous_scaleAt P r).comp hu)).measurable
      rcases S.parent (Sum.inr l) with w | w
      · exact continuous_const
      · exact (continuous_apply w).comp continuous_fst

/-- The gain over the volume, factor by factor. -/
lemma ofReal_gain_div_volume (γ : ℝ → Space) (P : Finset ℝ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (c : (Fin s → ℝ) × (Fin t → Space)) :
    ENNReal.ofReal (S.gain γ P r β c / S.volume γ P r c) =
      (∏ v : Fin t, radialFactor r β 3 (S.weight γ P r c (Sum.inl v))) *
        ∏ l : Fin s, radialFactor r β 1 (S.weight γ P r c (Sum.inr l)) := by
  have h : ∀ (d : ℕ) (v : Fin t ⊕ Fin s),
      0 ≤ gainFactor r β (S.weight γ P r c v) / S.weight γ P r c v ^ d := fun d v =>
    div_nonneg (gainFactor_nonneg hr (S.weight_nonneg γ P hr c v) β)
      (pow_nonneg (S.weight_nonneg γ P hr c v) d)
  simp only [radialFactor]
  rw [← ENNReal.ofReal_prod_of_nonneg fun v _ => h 3 _,
    ← ENNReal.ofReal_prod_of_nonneg fun l _ => h 1 _,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun v _ => h 3 _)]
  simp only [gain, volume, Fintype.prod_sum_type, Finset.prod_div_distrib, pow_one,
    div_mul_div_comm, gainFactor]

end Tree

variable {t s : ℕ}

/-- **The integral of the gain over the volume** is at most logarithmic in the radius to the
power of the number of vertices. -/
theorem lintegral_gain_le (t s m : ℕ) {β : ℝ} (hβ : 0 < β) (η C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ), CurveBounds γ P r η C →
      P.card ≤ m → ∀ S : Tree t s, S.Valid →
        ∫⁻ c in {c : (Fin s → ℝ) × (Fin t → Space) | ∀ l, c.1 l ∈ Ico 0 (2 * Real.pi)},
          ENNReal.ofReal (S.gain γ P r β c / S.volume γ P r c) ≤
            ENNReal.ofReal (C' * (1 + |Real.log r|) ^ (t + s)) := by
  set K₃ := 3 * (volume : Measure Space).real (Metric.ball 0 1) * (2 / β + 1)
  have hK₁ : 0 ≤ legConst β m := by unfold legConst; positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  refine ⟨K₃ ^ t * legConst β m ^ s, by positivity, fun γ P r hc hm S hS => ?_⟩
  have hr := hc.r_pos
  set L := 1 + |Real.log r|
  have hL : 0 ≤ L := by positivity
  have hγ : Continuous γ := hc.smooth.continuous
  -- the integral over the points in space
  have hspace : ∀ u : Fin s → ℝ,
      ∫⁻ y, ∏ v : Fin t, radialFactor r β 3 (S.weight γ P r (u, y) (Sum.inl v))
        ∂(volume : Measure (Fin t → Space)) ≤ ENNReal.ofReal (K₃ * L) ^ t := fun u => by
    rw [volume_pi]
    refine (lintegral_prod_le_pow (fun _ : Fin t => (volume : Measure Space))
      (fun v => S.index (Sum.inl v)) (S.index_injective.comp Sum.inl_injective) _ (fun v => ?_)
      (fun v y y' h => ?_) (ENNReal.ofReal (K₃ * L)) fun v y => ?_).trans_eq (by simp)
    · exact (measurable_radialFactor r β 3).comp
        ((S.measurable_weight hγ P r (Sum.inl v)).comp measurable_prodMk_left)
    · have hv : y v = y' v := h v le_rfl
      have hp : Diagram.knotPosition γ (u, y) (S.parent (Sum.inl v)) =
          Diagram.knotPosition γ (u, y') (S.parent (Sum.inl v)) := by
        have h0 : S.index (Sum.inl v) ≠ 0 := fun h0 => by simpa using hS.root_leg _ h0
        have hlt := hS.parent_lt _ h0
        rcases hw : S.parent (Sum.inl v) with w | w
        · exact h w (hw ▸ hlt).le
        · rfl
      simp only [Tree.weight, hv, hp]
    · have hp : ∀ z, Diagram.knotPosition γ (u, Function.update y v z) (S.parent (Sum.inl v)) =
          Diagram.knotPosition γ (u, y) (S.parent (Sum.inl v)) := fun z => by
        have h0 : S.index (Sum.inl v) ≠ 0 := fun h0 => by simpa using hS.root_leg _ h0
        have hlt := hS.parent_lt _ h0
        rcases hw : S.parent (Sum.inl v) with w | w
        · exact Function.update_of_ne (fun e => (hw ▸ hlt).ne (by rw [e])) _ _
        · rfl
      simp only [Tree.weight, hp, Function.update_self]
      rw [lintegral_sub_right_eq_self (fun z : Space => radialFactor r β 3 ‖z‖)]
      have h3 := lintegral_radialFactor_le Space (volume : Measure Space) hr hc.r_le hβ
      rw [finrank_euclideanSpace_fin] at h3
      refine h3.trans_eq (congrArg ENNReal.ofReal ?_)
      simp only [K₃, Nat.cast_ofNat]
      ring
  -- the integral over the parameters
  have hlegs : ∫⁻ u, ∏ l : Fin s, radialFactor r β 1 (S.weight γ P r (u, 0) (Sum.inr l))
      ∂Measure.pi (fun _ : Fin s => (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))) ≤
        ENNReal.ofReal (legConst β m * L) ^ s := by
    refine (lintegral_prod_le_pow _
      (fun l => S.index (Sum.inr l)) (S.index_injective.comp Sum.inr_injective) _ (fun l => ?_)
      (fun l u u' h => ?_) (ENNReal.ofReal (legConst β m * L)) fun l u => ?_).trans_eq (by simp)
    · exact (measurable_radialFactor r β 1).comp
        ((S.measurable_weight hγ P r (Sum.inr l)).comp measurable_prodMk_right)
    · have hl : u l = u' l := h l le_rfl
      simp only [Tree.weight, hl]
      split_ifs with h0
      · rfl
      · have hlt := hS.parent_lt _ h0
        obtain ⟨w, hw⟩ := Sum.isRight_iff.1 (hS.parent_leg _ h0 rfl)
        rw [hw] at hlt ⊢
        simp only [Sum.elim_inr, h w hlt.le]
    · simp only [Tree.weight, Function.update_self]
      split_ifs with h0
      · exact (lintegral_mono fun θ => le_add_left le_rfl).trans
          (lintegral_leg_le hm hr hc.r_le hβ 0)
      · have hlt := hS.parent_lt _ h0
        obtain ⟨w, hw⟩ := Sum.isRight_iff.1 (hS.parent_leg _ h0 rfl)
        rw [hw] at hlt ⊢
        simp only [Sum.elim_inr, Function.update_of_ne (fun e => hlt.ne (by rw [e]) : w ≠ l)]
        refine (lintegral_mono fun θ => ?_).trans (lintegral_leg_le hm hr hc.r_le hβ (u w))
        rcases min_choice (circleDist θ (u w)) (scaleAt P r θ) with e | e <;> rw [e]
        · exact le_add_right le_rfl
        · exact le_add_left le_rfl
  -- the product
  have hset : {c : (Fin s → ℝ) × (Fin t → Space) | ∀ l, c.1 l ∈ Ico 0 (2 * Real.pi)} =
      (univ.pi fun _ => Ico 0 (2 * Real.pi)) ×ˢ univ := by
    ext c
    simp
  have hmv : ∀ v, Measurable fun c : (Fin s → ℝ) × (Fin t → Space) =>
      radialFactor r β 3 (S.weight γ P r c (Sum.inl v)) := fun v =>
    (measurable_radialFactor r β 3).comp (S.measurable_weight hγ P r _)
  have hml : ∀ l, Measurable fun c : (Fin s → ℝ) × (Fin t → Space) =>
      radialFactor r β 1 (S.weight γ P r c (Sum.inr l)) := fun l =>
    (measurable_radialFactor r β 1).comp (S.measurable_weight hγ P r _)
  have hu : ∀ u y l, S.weight γ P r (u, y) (Sum.inr l) = S.weight γ P r (u, 0) (Sum.inr l) :=
    fun u y l => rfl
  simp only [S.ofReal_gain_div_volume γ P hr β]
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (show Measurable fun c : (Fin s → ℝ) × (Fin t → Space) =>
      (∏ v, radialFactor r β 3 (S.weight γ P r c (Sum.inl v))) *
        ∏ l, radialFactor r β 1 (S.weight γ P r c (Sum.inr l)) from
      (Finset.measurable_prod _ fun v _ => hmv v).mul
        (Finset.measurable_prod _ fun l _ => hml l)).aemeasurable]
  simp only [hu]
  refine (lintegral_mono fun u => ?_).trans (b := ∫⁻ u, ENNReal.ofReal (K₃ * L) ^ t *
    ∏ l : Fin s, radialFactor r β 1 (S.weight γ P r (u, 0) (Sum.inr l))
      ∂(volume : Measure (Fin s → ℝ)).restrict (univ.pi fun _ => Ico 0 (2 * Real.pi))) ?_
  · rw [lintegral_mul_const _
      (show Measurable fun y => ∏ v, radialFactor r β 3 (S.weight γ P r (u, y) (Sum.inl v)) from
        Finset.measurable_prod _ fun v _ => (hmv v).comp measurable_prodMk_left)]
    exact mul_le_mul' (hspace u) le_rfl
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), volume_pi,
    Measure.restrict_pi_pi]
  refine (mul_le_mul' le_rfl hlegs).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, pow_add]
  congr 1
  ring_nf

/-- The volume is positive at configurations of distinct points. -/
theorem Tree.volume_pos {γ : ℝ → Space} {P : Finset ℝ} {r : ℝ} (hr : 0 < r) {S : Tree t s}
    (hS : S.Valid) {c : (Fin s → ℝ) × (Fin t → Space)}
    (hI : ∀ l, c.1 l ∈ Ico 0 (2 * Real.pi))
    (hinj : Function.Injective (Diagram.knotPosition γ c)) : 0 < S.volume γ P r c := by
  have hne : ∀ v, S.index v ≠ 0 → v ≠ S.parent v := fun v h0 e =>
    (hS.parent_lt v h0).ne (by rw [← e])
  refine mul_pos (Finset.prod_pos fun v _ => pow_pos ?_ 3) (Finset.prod_pos fun l _ => ?_)
  · refine norm_pos_iff.2 (sub_ne_zero.2 fun e => hne (Sum.inl v) ?_ (hinj e))
    exact fun h0 => by simpa using hS.root_leg _ h0
  · simp only [Tree.weight]
    split_ifs with h0
    · exact scaleAt_pos P hr _
    · refine lt_min (norm_pos_iff.2 ?_) (scaleAt_pos P hr _)
      obtain ⟨w, hw⟩ := Sum.isRight_iff.1 (hS.parent_leg _ h0 rfl)
      simp only [hw, Sum.elim_inr]
      intro e
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [AddCircle.coe_sub, sub_eq_zero, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
        (by simpa using hI l) (by simpa using hI w)] at e
      exact hne _ h0 (by rw [hw]; exact hinj (by simp [Diagram.knotPosition, e]))

/-- **Integrability from the gain**: a function that is bounded, on configurations with distinct
points each having a valid closest tree, by `A` times the gain over the volume is integrable,
with an integral at most logarithmic in the radius. -/
theorem exists_integrableOn_of_gain (t s m : ℕ) {β : ℝ} (hβ : 0 < β) (η C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ), CurveBounds γ P r η C →
      P.card ≤ m → ∀ (E : Set ((Fin s → ℝ) × (Fin t → Space)))
        (f : (Fin s → ℝ) × (Fin t → Space) → ℝ) (A : ℝ), 0 ≤ A → MeasurableSet E →
        AEStronglyMeasurable f (volume.restrict E) →
        (∀ c ∈ E, (∀ l, c.1 l ∈ Ico 0 (2 * Real.pi)) ∧
          Function.Injective (Diagram.knotPosition γ c) ∧
          ∃ S : Tree t s, S.Valid ∧ S.IsClosest γ c) →
        (∀ c ∈ E, ∀ S : Tree t s, S.Valid → S.IsClosest γ c →
          |f c| * S.volume γ P r c ≤ A * S.gain γ P r β c) →
        IntegrableOn f E ∧ ∫ c in E, |f c| ≤ A * C' * (1 + |Real.log r|) ^ (t + s) := by
  classical
  have := Tree.finite (t := t) (s := s)
  have := Fintype.ofFinite (Tree t s)
  obtain ⟨C', hC', hmain⟩ := lintegral_gain_le t s m hβ η C
  set V := Finset.univ.filter fun S : Tree t s => S.Valid
  refine ⟨V.card * C', by positivity, fun γ P r hc hm E f A hA hE hf hmem hbound => ?_⟩
  have hr := hc.r_pos
  have hmeas : ∀ S : Tree t s,
      Measurable fun c => ENNReal.ofReal (S.gain γ P r β c / S.volume γ P r c) := fun S => by
    simp only [S.ofReal_gain_div_volume γ P hr β]
    exact (Finset.measurable_prod _ fun v _ => (measurable_radialFactor r β 3).comp
      (S.measurable_weight hc.smooth.continuous P r _)).mul
      (Finset.measurable_prod _ fun l _ => (measurable_radialFactor r β 1).comp
      (S.measurable_weight hc.smooth.continuous P r _))
  set M : ℝ := A * (V.card * C') * (1 + |Real.log r|) ^ (t + s)
  have hM : 0 ≤ M := by positivity
  have hfin : ∫⁻ c in E, ‖f c‖ₑ ≤ ENNReal.ofReal M := by
    refine (setLIntegral_mono' hE fun c hcE => ?_).trans (b := ∫⁻ c in E,
      ENNReal.ofReal A * ∑ S ∈ V, ENNReal.ofReal (S.gain γ P r β c / S.volume γ P r c)) ?_
    · obtain ⟨hI, hinj, S, hS, hcl⟩ := hmem c hcE
      have hv := Tree.volume_pos (P := P) hr hS hI hinj
      refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum
        (f := fun S : Tree t s => ENNReal.ofReal (S.gain γ P r β c / S.volume γ P r c))
        (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)))
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hA, ← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hv).2 (hbound c hcE S hS hcl))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun S _ => hmeas S]
    refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul V _
      (ENNReal.ofReal (C' * (1 + |Real.log r|) ^ (t + s))) fun S hS => ?_)).trans_eq ?_
    · exact (lintegral_mono_set fun c hcE => (hmem c hcE).1).trans
        (hmain γ P r hc hm S (Finset.mem_filter.1 hS).2)
    · rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_mul hA, nsmul_eq_mul]
      congr 1
      ring
  have hint : IntegrableOn f E := ⟨hf, hfin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun c => abs_nonneg _) hint.abs.1]
  simp only [← Real.enorm_eq_ofReal_abs]
  exact ENNReal.toReal_le_of_le_ofReal hM hfin

end Jacobi.Universality

end
