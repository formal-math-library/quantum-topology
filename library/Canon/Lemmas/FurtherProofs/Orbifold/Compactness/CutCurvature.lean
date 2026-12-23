/-
The curvature of connections over an orbifold which are cut off.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction

/-!
# The curvature of a connection which is cut off

A connection is multiplied by a function which is zero in a small hole and one outside of a larger
one.  If the connection is small in between, then so is the change of the curvature.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.curvature_smul`: the curvature.
* `FurtherProofs.Orbifold.QuaternionBundle.eLpNorm_cutoff_le`: the self-dual part of the
  curvature, if the connection is small where the function changes.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- The norm of a function which is bounded outside of a set and a quadratic expression on it. -/
private theorem eLpNorm_quadratic_le {X V : Type*} [NormedAddCommGroup V] [MeasurableSpace X]
    {μ : Measure X} {S D : Set X} (hS : MeasurableSet S) {f : X → V}
    (hf : AEStronglyMeasurable (fun x => ‖f x‖) (μ.restrict S)) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    eLpNorm (fun x => b + S.indicator (fun x => c * ‖f x‖ + ‖f x‖ ^ 2) x) (5 / 2) (μ.restrict D) ≤
      ENNReal.ofReal b * μ D ^ (2 / 5 : ℝ) + (ENNReal.ofReal c * (eLpNorm f 5 (μ.restrict S) *
        μ S ^ (1 / 5 : ℝ)) + eLpNorm f 5 (μ.restrict S) ^ 2) := by
  have hp : (1 : ℝ≥0∞) ≤ 5 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hpt : (5 / 2 : ℝ≥0∞) ≠ ⊤ := (ENNReal.div_lt_top (by simp) (by simp)).ne
  have hp5 : (5 / 2 : ℝ≥0∞) ≤ 5 := ENNReal.div_le_of_le_mul (by norm_num)
  have hp' : (5 / 2 : ℝ≥0∞).toReal = 5 / 2 := by simp [ENNReal.toReal_div]
  have h1 : AEStronglyMeasurable (fun x => c * ‖f x‖) (μ.restrict S) := hf.const_mul c
  have h2 : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (μ.restrict S) := hf.pow 2
  have h3 : AEStronglyMeasurable (S.indicator fun x => c * ‖f x‖ + ‖f x‖ ^ 2) μ :=
    (aestronglyMeasurable_indicator_iff hS).2 (h1.add h2)
  refine (eLpNorm_add_le aestronglyMeasurable_const h3.restrict hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_const' _ (zero_lt_one.trans_le hp).ne' hpt, Measure.restrict_apply_univ, hp',
      Real.enorm_of_nonneg hb]
    norm_num
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  refine (eLpNorm_add_le h1 h2 hp).trans (add_le_add ?_ ?_)
  · have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp5 hf
    rw [eLpNorm_norm, eLpNorm_norm, Measure.restrict_apply_univ, hp', ENNReal.toReal_ofNat] at h4
    have h5 := eLpNorm_const_smul c (fun x => ‖f x‖) (5 / 2) (μ.restrict S)
    rw [eLpNorm_norm, Real.enorm_of_nonneg hc] at h5
    refine h5.trans_le (mul_le_mul' le_rfl (h4.trans_eq ?_))
    norm_num
  · have h4 := eLpNorm_norm_rpow (p := 5 / 2) (μ := μ.restrict S) f (q := 2) two_pos
    have h5 : (5 / 2 : ℝ≥0∞) * ENNReal.ofReal 2 = 5 := by
      rw [ENNReal.ofReal_ofNat]
      exact ENNReal.div_mul_cancel (by simp) (by simp)
    rw [h5] at h4
    exact_mod_cast h4.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {χ : X → ℝ} {x : X}

/-- **The curvature of a connection which is cut off.** -/
theorem curvature_smul (hχ : IsDiffFunctionAt I χ x) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    F.curvature (fun y => χ y • a y) i j x =
      χ x • F.curvature a i j x + ((1 - χ x) • F.curvature 0 i j x +
        (T.frameDeriv i χ x • a x j - T.frameDeriv j χ x • a x i) +
          (χ x ^ 2 - χ x) • ⁅a x i, a x j⁆) := by
  rw [curvature_eq (ha.smul hχ), curvature_eq ha, MetricBundle.extDeriv, MetricBundle.extDeriv,
    MetricBundle.deriv_smul hχ ha, MetricBundle.deriv_smul hχ ha]
  simp only [PiLp.add_apply, PiLp.smul_apply, Ring.lie_def, smul_mul_smul_comm]
  module

/-- **The change of the curvature.** -/
theorem norm_curvature_smul_sub_le (hχ : IsDiffFunctionAt I χ x) (ha : F.forms.IsDiffAt a x)
    (hχx : χ x ∈ Icc 0 1) {c : ℝ} (hc : ∀ i, |T.frameDeriv i χ x| ≤ c) (i j : Fin n) :
    ‖F.curvature (fun y => χ y • a y) i j x - χ x • F.curvature a i j x‖ ≤
      ‖F.curvature 0 i j x‖ + (2 * c * ‖a x‖ + 2 * ‖a x‖ ^ 2) := by
  have h1 (k : Fin n) : ‖a x k‖ ≤ ‖a x‖ := PiLp.norm_apply_le _ k
  have h2 (k l : Fin n) : ‖T.frameDeriv k χ x • a x l‖ ≤ c * ‖a x‖ := by
    rw [norm_smul]
    exact mul_le_mul (hc k) (h1 l) (norm_nonneg _) ((abs_nonneg _).trans (hc k))
  have h3 : ‖(1 - χ x) • F.curvature 0 i j x‖ ≤ ‖F.curvature 0 i j x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hχx.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχx.1])
  have h4 : ‖(χ x ^ 2 - χ x) • ⁅a x i, a x j⁆‖ ≤ 2 * ‖a x‖ ^ 2 := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hχx.1, hχx.2]
    · have h5 (k l : Fin n) : ‖a x k * a x l‖ ≤ ‖a x‖ ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (h1 k) (h1 l) (norm_nonneg _) (norm_nonneg _)
      rw [Ring.lie_def, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h5 i j) (h5 j i))
  rw [curvature_smul hχ ha, add_sub_cancel_left, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add h3 ((norm_add_le _ _).trans (add_le_add ?_ h4)))
  refine (norm_sub_le _ _).trans ((add_le_add (h2 i j) (h2 j i)).trans_eq ?_)
  ring

open PropertyP (FormSpace selfDualForm)

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → FormSpace} {v : X → ℍ[ℝ]}
  {S D : Set X} {b c : ℝ}

omit [I.Boundaryless] in
/-- Curvatures whose components are close to multiples of each other. -/
private theorem norm_le_of_curvature {B : X → FormSpace} {e t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, ‖F.curvature B i j x - t • F.curvature A i j x‖ ≤ 2 * e) :
    ‖selfDualForm (F.selfDualCurvature B) x‖ ≤
      t * ‖selfDualForm (F.selfDualCurvature A) x‖ + 12 * e ∧
    F.energyDensity B x ≤ 2 * (t ^ 2 * F.energyDensity A x) + 48 * e ^ 2 := by
  constructor
  · have h1 : ‖selfDualForm (F.selfDualCurvature B) x -
        t • selfDualForm (F.selfDualCurvature A) x‖ ≤ 12 * e := by
      refine (PropertyP.norm_le_sum_norm _).trans ?_
      have h2 (i : Fin 3) :
          ‖F.selfDualCurvature B i x - t • F.selfDualCurvature A i x‖ ≤ 4 * e := by
        simp only [selfDualCurvature, PropertyP.selfDual]
        rw [smul_add, add_sub_add_comm]
        exact (norm_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by ring))
      rw [Fin.sum_univ_succ, Fin.sum_univ_three]
      have h3 : (selfDualForm (F.selfDualCurvature B) x -
          t • selfDualForm (F.selfDualCurvature A) x) 0 = 0 := by simp [selfDualForm]
      rw [h3, norm_zero, zero_add]
      exact (add_le_add (add_le_add (h2 0) (h2 1)) (h2 2)).trans_eq (by ring)
    have h2 := norm_le_norm_add_norm_sub' (selfDualForm (F.selfDualCurvature B) x)
      (t • selfDualForm (F.selfDualCurvature A) x)
    rw [norm_smul, Real.norm_of_nonneg ht] at h2
    linarith
  · have h1 (i j : Fin 4) :
        ‖F.curvature B i j x‖ ^ 2 ≤ 2 * (t ^ 2 * ‖F.curvature A i j x‖ ^ 2) + 8 * e ^ 2 := by
      have h3 := norm_le_norm_add_norm_sub' (F.curvature B i j x) (t • F.curvature A i j x)
      rw [norm_smul, Real.norm_of_nonneg ht] at h3
      have h4 : ‖F.curvature B i j x‖ ≤ t * ‖F.curvature A i j x‖ + 2 * e := by linarith [h i j]
      nlinarith [norm_nonneg (F.curvature B i j x), sq_nonneg (t * ‖F.curvature A i j x‖ - 2 * e)]
    simp only [energyDensity, Fin.sum_univ_three]
    linarith [h1 0 (Fin.succ 0), h1 0 (Fin.succ 1), h1 0 (Fin.succ 2),
      h1 (Fin.succ (0 + 1)) (Fin.succ (0 + 2)), h1 (Fin.succ (1 + 1)) (Fin.succ (1 + 2)),
      h1 (Fin.succ (2 + 1)) (Fin.succ (2 + 2))]

omit [I.Boundaryless] in
/-- Conjugate curvatures have the same norms. -/
theorem norm_eq_of_curvature_eq {B : X → FormSpace} {q : ℍ[ℝ]} (hq : ‖q‖ = 1)
    (h : ∀ i j, F.curvature B i j x = q⁻¹ * F.curvature A i j x * q) :
    ‖selfDualForm (F.selfDualCurvature B) x‖ = ‖selfDualForm (F.selfDualCurvature A) x‖ ∧
      F.energyDensity B x = F.energyDensity A x := by
  have h1 (i : Fin 3) : ‖F.selfDualCurvature B i x‖ = ‖F.selfDualCurvature A i x‖ := by
    simp [selfDualCurvature, PropertyP.selfDual, h, ← mul_add, ← add_mul, hq]
  exact ⟨by simp [PiLp.norm_eq_of_L2, selfDualForm, Fin.sum_univ_succ, h1],
    by simp [energyDensity, h, hq]⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **The curvature of a connection which is cut off** where it is small in a gauge. -/
theorem eLpNorm_cutoff_le (hA : F.IsConnection A) (hS : IsOpen S) (hD : MeasurableSet D)
    (hD1 : T.volume D ≤ 1) (hv : ∀ x ∈ S, F.IsSmoothAt v x ∧ ‖v x‖ = 1)
    (hχ : IsSmoothFunction I χ) (hχ1 : ∀ x, χ x ∈ Icc 0 1) (hχD : ∀ x ∈ D \ S, χ =ᶠ[𝓝 x] 0)
    (hc0 : 0 ≤ c) (hc : ∀ x i, |T.frameDeriv i χ x| ≤ c) (hb0 : 0 ≤ b)
    (hb : ∀ x ∈ D, ∀ i j, ‖F.curvature 0 i j x‖ ≤ b) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal b * T.volume D ^ (2 / 5 : ℝ) + (ENNReal.ofReal c *
      (eLpNorm (F.gaugeTransform v A) 5 (T.volume.restrict S) * T.volume S ^ (1 / 5 : ℝ)) +
        eLpNorm (F.gaugeTransform v A) 5 (T.volume.restrict S) ^ 2) ≤ δ) :
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≤ 5 / 2 →
      eLpNorm (selfDualForm (F.selfDualCurvature fun x => χ x • F.gaugeTransform v A x)) p
        (T.volume.restrict D) ≤
          eLpNorm (selfDualForm (F.selfDualCurvature A)) p (T.volume.restrict S) + 12 * δ) ∧
    ∫⁻ x in D, ENNReal.ofReal (F.energyDensity (fun x => χ x • F.gaugeTransform v A x) x)
        ∂T.volume ≤
      2 * ∫⁻ x in S, ENNReal.ofReal (F.energyDensity A x) ∂T.volume + 48 * δ ^ 2 := by
  set a := F.gaugeTransform v A with ha
  set B : X → FormSpace := fun x => χ x • a x with hB
  set e : X → ℝ := fun x => b + S.indicator (fun x => c * ‖a x‖ + ‖a x‖ ^ 2) x with he
  have hsm {x : X} (hx : x ∈ S) : F.forms.IsSmoothAt a x :=
    (hA.isSmoothAt_gaugeTransform (eventually_of_mem (hS.mem_nhds hx) hv)).1
  have hac : AEStronglyMeasurable (fun x => ‖a x‖) (T.volume.restrict S) :=
    ContinuousOn.aestronglyMeasurable (fun x hx => (hsm hx).continuousAt_norm.continuousWithinAt)
      hS.measurableSet
  have hem : AEStronglyMeasurable e T.volume := aestronglyMeasurable_const.add
    ((aestronglyMeasurable_indicator_iff hS.measurableSet).2 ((hac.const_mul c).add (hac.pow 2)))
  -- the pointwise estimates
  have hpt (x : X) (hx : x ∈ D) :
      ‖selfDualForm (F.selfDualCurvature B) x‖ ≤
        S.indicator (fun x => ‖selfDualForm (F.selfDualCurvature A) x‖) x + 12 * e x ∧
      F.energyDensity B x ≤ 2 * S.indicator (F.energyDensity A) x + 48 * e x ^ 2 := by
    by_cases hxS : x ∈ S
    · obtain ⟨h1, h2⟩ := norm_eq_of_curvature_eq (F := F) (A := A) (B := a) (hv x hxS).2
        (curvature_gaugeTransform (hA.1.isDiffAt x) (hv x hxS).1
          (norm_ne_zero_iff.1 (by simp [(hv x hxS).2])))
      obtain ⟨h3, h4⟩ := norm_le_of_curvature (F := F) (A := a) (B := B) (x := x) (e := e x)
        (hχ1 x).1 fun i j => by
          refine (norm_curvature_smul_sub_le (hχ.isDiffFunctionAt x) (hsm hxS).isDiffAt (hχ1 x)
            (hc x) i j).trans ?_
          rw [he]
          dsimp only
          rw [indicator_of_mem hxS]
          linarith [hb x hx i j]
      rw [h1] at h3
      rw [h2] at h4
      rw [indicator_of_mem hxS, indicator_of_mem hxS]
      refine ⟨h3.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x).2) le_rfl),
        h4.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (F.energyDensity_nonneg A x) (pow_le_one₀ (hχ1 x).1 (hχ1 x).2)) two_pos.le) le_rfl)⟩
    · have h1 : B =ᶠ[𝓝 x] 0 := (hχD x ⟨hx, hxS⟩).mono fun y hy => by
        simp only [hB, hy, Pi.zero_apply, zero_smul]
      have h2 := norm_le_of_curvature (F := F) (A := A) (B := B) (x := x) (e := e x) le_rfl
        fun i j => by
          rw [zero_smul, sub_zero, curvature_congr h1, he]
          dsimp only
          rw [indicator_of_notMem hxS, add_zero]
          linarith [hb x hx i j]
      rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
      simpa using h2
  have hle {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≤ 5 / 2) : eLpNorm e p (T.volume.restrict D) ≤ δ := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hem.restrict (s := D))
    have hpt : (5 / 2 : ℝ≥0∞) ≠ ⊤ := (ENNReal.div_lt_top (by simp) (by simp)).ne
    refine h1.trans (le_trans (mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one ?_ ?_))
      ((eLpNorm_quadratic_le hS.measurableSet hac hb0 hc0).trans hδ))
    · rwa [Measure.restrict_apply_univ]
    · refine sub_nonneg.2 (one_div_le_one_div_of_le ?_ (ENNReal.toReal_mono hpt hp))
      exact ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' (hp.trans_lt hpt.lt_top).ne
  refine ⟨fun p hp1 hp => ?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun x => ‖selfDualForm (F.selfDualCurvature A) x‖) T.volume :=
      (isSmooth_selfDualCurvature hA.1).stronglyMeasurable.norm.aestronglyMeasurable
    refine (eLpNorm_mono_ae_real (ae_restrict_of_forall_mem hD fun x hx => (hpt x hx).1)).trans ?_
    refine (eLpNorm_add_le (h1.indicator hS.measurableSet).restrict (hem.const_mul 12).restrict
      hp1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet, eLpNorm_norm]
    · refine (eLpNorm_const_smul (12 : ℝ) e p (T.volume.restrict D)).trans_le
        (mul_le_mul' (le_of_eq ?_) (hle hp1 hp))
      rw [Real.enorm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
  · have h1 : eLpNorm e 2 (T.volume.restrict D) ^ 2 = ∫⁻ x in D, ‖e x‖ₑ ^ 2 ∂T.volume := by
      have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := e) (μ := T.volume.restrict D)
        two_ne_zero
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h2
    calc _ ≤ ∫⁻ x in D, (2 * S.indicator (fun x => ENNReal.ofReal (F.energyDensity A x)) x +
          48 * ‖e x‖ₑ ^ 2) ∂T.volume := by
          refine setLIntegral_mono' hD fun x hx => ?_
          refine (ENNReal.ofReal_le_ofReal (hpt x hx).2).trans (ENNReal.ofReal_add_le.trans ?_)
          rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
          refine add_le_add (mul_le_mul' le_rfl (le_of_eq ?_)) le_rfl
          by_cases hxS : x ∈ S
          · rw [indicator_of_mem hxS, indicator_of_mem hxS]
          · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, ENNReal.ofReal_zero]
      _ = 2 * (∫⁻ x in D, S.indicator (fun x => ENNReal.ofReal (F.energyDensity A x)) x ∂T.volume) +
          48 * eLpNorm e 2 (T.volume.restrict D) ^ 2 := by
          have h2 : Measurable (S.indicator fun x => ENNReal.ofReal (F.energyDensity A x)) :=
            (continuous_energyDensity hA).measurable.ennreal_ofReal.indicator hS.measurableSet
          rw [lintegral_add_left (h2.const_mul 2), lintegral_const_mul _ h2, h1,
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl
            (pow_le_pow_left' (hle one_le_two ?_) 2))
          · rw [← lintegral_indicator hS.measurableSet]
            exact setLIntegral_le_lintegral _ _
          · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
            norm_num

end FurtherProofs.Orbifold.QuaternionBundle
