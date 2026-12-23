/-
Solutions on a manifold with an infinite end, replaced by their limits far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Interpolation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.NearGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby

/-!
# Solutions cut off on an infinite end

On a manifold with an infinite end let the solution `a` of the perturbed equation of
anti-self-duality tend to the connection `x`, which solves the equation on the end.  Replace `a` by
`x` from the time `r + 1` on.  The result is close to `a`, it solves the equation up to a small
error, and the constants of the estimates are bounded, uniformly for large `r`.

## Main definitions

* `FurtherProofs.PropertyP.HasEndLimit he P s a x`: the connection `a` tends to `x`.
* `FurtherProofs.PropertyP.truncate s r x a`: the connection `a`, replaced by `x`.

## Main results

* `FurtherProofs.PropertyP.HasEndLimit.eventually_eLpNorm_le`: it is close to `a` and almost a
  solution.
* `FurtherProofs.PropertyP.HasEndLimit.exists_isSliceBound`: the constants.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type*} {ι : Type*} {s : M → ℝ} {r : ℝ} {y : M}

/-- The form which is `a` where `s ≤ r` and `x` where `r + 1 ≤ s`. -/
def truncate (s : M → ℝ) (r : ℝ) : (ι → M → ℍ[ℝ]) → (ι → M → ℍ[ℝ]) → ι → M → ℍ[ℝ] :=
  interpolate fun y => stepCutoff r (s y)

theorem truncate_eq_left (x a : ι → M → ℍ[ℝ]) (h : s y ≤ r) (i : ι) :
    truncate s r x a i y = a i y :=
  interpolate_eq_left (φ := fun y => stepCutoff r (s y)) (stepCutoff_eq_one h) i

theorem truncate_eq_right (x a : ι → M → ℍ[ℝ]) (h : r + 1 ≤ s y) (i : ι) :
    truncate s r x a i y = x i y :=
  interpolate_eq_right (φ := fun y => stepCutoff r (s y)) (stepCutoff_eq_zero h) i

/-- The connection changes on the end only. -/
theorem norm_toForm_truncate_sub_le (x a : Fin 4 → M → ℍ[ℝ]) (r : ℝ) (y : M) :
    ‖toForm (truncate s r x a - a) y‖ ≤ ‖{y | r ≤ s y}.indicator (toForm (a - x)) y‖ := by
  have h1 : toForm (truncate s r x a - a) y = (stepCutoff r (s y) - 1) • toForm (a - x) y := by
    ext i : 1
    show x i y + stepCutoff r (s y) • (a i y - x i y) - a i y =
      (stepCutoff r (s y) - 1) • (a i y - x i y)
    module
  rw [h1]
  by_cases hy : r ≤ s y
  · rw [indicator_of_mem (by exact hy), norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [stepCutoff_nonneg r (s y)]
    · linarith [stepCutoff_le_one r (s y)]
  · rw [indicator_of_notMem (by exact hy), stepCutoff_eq_one (not_le.1 hy).le, sub_self, zero_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

theorem isConnection_truncate {e : ι → (x : M) → TangentSpace I x} (hs : IsNeckTimeFunction G e s)
    {x a : ι → M → ℍ[ℝ]} (hx : IsConnection I q x) (ha : IsConnection I q a) (r : ℝ) :
    IsConnection I q (truncate s r x a) := fun i => by
  have h1 := IsConnection.fun_smul (φ := fun y => stepCutoff r (s y)) (ha.sub hx)
    ((contDiff_stepCutoff r).comp_contMDiff hs.contMDiff) fun g y => by rw [hs.smul]
  exact (hx.add h1) i

/-- The derivative of the cut-off. -/
theorem abs_frameDeriv_stepCutoff_le {e : ι → (x : M) → TangentSpace I x}
    (hs : IsNeckTimeFunction G e s) {D : ℝ} (hD : ∀ r t, |deriv (stepCutoff r) t| ≤ D) (r : ℝ)
    (i : ι) (y : M) : |frameDeriv e i (fun y => stepCutoff r (s y)) y| ≤ D := by
  rw [frameDeriv_comp_real ((contDiff_stepCutoff r).differentiable (by simp) _)
    (hs.contMDiff.mdifferentiableAt (by simp)), abs_mul]
  exact (mul_le_mul (hD r _) (hs.abs_frameDeriv_le i y) (abs_nonneg _)
    ((abs_nonneg _).trans (hD r 0))).trans_eq (mul_one D)

variable [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The curvature does not change before the end. -/
theorem selfDualCurvature_truncate (he : IsLocalFrameOn I E ∞ e univ) (hs : Continuous s)
    (x a : Fin 4 → M → ℍ[ℝ]) (hy : s y < r) (i : Fin 3) :
    selfDualCurvature he (truncate s r x a) i y = selfDualCurvature he a i y := by
  have h2 : ∀ i, truncate s r x a i =ᶠ[𝓝 y] a i := fun i => by
    filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hy] with z hz
    exact truncate_eq_left x a (le_of_lt hz) i
  simp only [selfDualCurvature, selfDual, curvature_congr he h2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The connection `a` tends to the connection `x` on the end `0 < s`, and `x` solves the equation
where `1 < s`. -/
structure HasEndLimit (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (s : M → ℝ) (a x : Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I q x
  selfDualCurvature_add (i : Fin 3) (y : M) : 1 < s y →
    selfDualCurvature he x i y + P.toFun x i y = 0
  memLp : MemLp ({y | 0 < s y}.indicator (toForm (a - x))) 2 (frameVolume e)
  exists_norm_le : ∃ m : ℝ≥0, ∀ y, 0 < s y → ‖toForm (a - x) y‖ ≤ m

namespace HasEndLimit

variable {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {a x : Fin 4 → M → ℍ[ℝ]} (h : HasEndLimit he P s a x)
include h

/-- The difference is in `L⁴`. -/
theorem memLp_four : MemLp ({y | 0 < s y}.indicator (toForm (a - x))) 4 (frameVolume e) := by
  obtain ⟨m, hm⟩ := h.exists_norm_le
  have h1 : toForm ((fun i => {y | 0 < s y}.indicator (a i)) -
      fun i => {y | 0 < s y}.indicator (x i)) = {y | 0 < s y}.indicator (toForm (a - x)) := by
    funext y
    by_cases hy : 0 < s y
    · ext i : 1
      simp [indicator_of_mem (show y ∈ {y | 0 < s y} from hy)]
    · ext i : 1
      simp [indicator_of_notMem (show y ∉ {y | 0 < s y} from hy)]
  rw [← h1]
  refine IsNear.memLp_four ⟨by rw [h1]; exact h.memLp, m, fun y => ?_⟩
  rw [h1]
  by_cases hy : 0 < s y
  · rw [indicator_of_mem (by exact hy)]
    exact hm y hy
  · rw [indicator_of_notMem (by exact hy), norm_zero]
    exact m.coe_nonneg

/-- The difference tends to zero far out. -/
theorem tendsto_eLpNorm_indicator (hs : Continuous s) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    Tendsto (fun r => eLpNorm ({y | r ≤ s y}.indicator (toForm (a - x))) p (frameVolume e)) atTop
      (𝓝 0) := by
  have h1 : MemLp ({y | 0 < s y}.indicator (toForm (a - x))) p (frameVolume e) := by
    rcases hp with rfl | rfl
    exacts [h.memLp, h.memLp_four]
  refine (tendsto_eLpNorm_indicator_le hs.measurable (by rcases hp with rfl | rfl <;> simp)
    (by rcases hp with rfl | rfl <;> simp) h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h2 : {y | r ≤ s y} ∩ {y | 0 < s y} = {y | r ≤ s y} :=
    inter_eq_left.2 fun y (hy : r ≤ s y) => hr.trans_le hy
  rw [indicator_indicator, h2]

/-- **The error of the equation** after the change. -/
theorem eLpNorm_selfDualForm_truncate_le (ht : IsTwist e q) (hs : IsNeckTimeFunction G e s)
    (hP : P.IsLocalOver fun y => max 0 (s y)) (ha : IsConnection I q a)
    (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0) :
    ∃ K : ℝ≥0, ∀ r, 1 < r → eLpNorm (selfDualForm (selfDualCurvature he (truncate s r x a) +
      P.toFun (truncate s r x a))) 2 (frameVolume e) ≤
        K * eLpNorm ({y | r ≤ s y}.indicator (toForm (a - x))) 2 (frameVolume e) := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨m, hm⟩ := h.exists_norm_le
  lift D to ℝ≥0 using hD0
  refine ⟨12 * (D + m) + 8 * P.majorant.bound, fun r hr1 => ?_⟩
  have hr : 0 < r := one_pos.trans hr1
  set φ : M → ℝ := fun y => stepCutoff r (s y)
  set b' := {y | r ≤ s y}.indicator (toForm (a - x))
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (contDiff_stepCutoff r).comp_contMDiff hs.contMDiff
  have hsc : Continuous s := hs.contMDiff.continuous
  have key : ∀ y, ‖selfDualForm (selfDualCurvature he (truncate s r x a) +
      P.toFun (truncate s r x a)) y‖ₑ ≤ (12 * (D + m) : ℝ≥0) * ‖b' y‖ₑ +
        2 * P.majorant.toFun (formSize (components b')) y := fun y => by
    rcases lt_or_ge (s y) r with hy | hy
    · have h1 : selfDualForm (selfDualCurvature he (truncate s r x a) +
          P.toFun (truncate s r x a)) y = 0 := by
        ext i : 1
        refine Fin.cases rfl (fun i => ?_) i
        show selfDualCurvature he (truncate s r x a) i y + P.toFun (truncate s r x a) i y = 0
        rw [selfDualCurvature_truncate he hsc x a hy,
          hP.toFun_eq (isConnection_truncate hs h.isConnection ha r) ha fun z hz i =>
            truncate_eq_left x a ((le_max_right 0 (s z)).trans (hz.trans_le
              (max_le hr.le hy.le))) i, ha0]
      rw [h1, enorm_zero]
      exact bot_le
    · have h1 : b' y = toForm (a - x) y := indicator_of_mem (by exact hy) _
      have h2 := enorm_selfDualForm_interpolate_le (D := D) ht h.isConnection ha hφ
        (fun g y => congrArg (stepCutoff r) (hs.smul g y))
        (fun z => ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩)
        (abs_frameDeriv_stepCutoff_le hs hD r · y) (hm y (hr.trans_le hy))
        (fun i => h.selfDualCurvature_add i y (hr1.trans_le hy)) fun i => ha0 i y
      refine h2.trans_eq ?_
      rw [h1, hP (formSize (a - x)) (formSize (components b')) y fun z hz => ?_]
      have h3 : r ≤ s z := by
        have hz' : max 0 (s z) = max 0 (s y) := hz
        rw [max_eq_right (hr.le.trans hy)] at hz'
        by_contra h3
        exact (max_lt hr (not_le.1 h3)).not_ge (hy.trans_eq hz'.symm)
      have h4 : b' z = toForm (a - x) z := indicator_of_mem (by exact h3) _
      simp only [formSize, components, h4]
      rfl
  have hc : Continuous (toForm (a - x)) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ((ha.sub h.isConnection) i).1.continuous)
  have hr' : MeasurableSet {y | r ≤ s y} := measurableSet_le measurable_const hsc.measurable
  have hb' : AEStronglyMeasurable b' (frameVolume e) := hc.aestronglyMeasurable.indicator hr'
  have hb : Measurable (formSize (components b')) := Finset.measurable_fun_sum _ fun i _ => by
    have h1 : components b' i = {y | r ≤ s y}.indicator ((a - x) i) := by
      funext y
      by_cases hy : r ≤ s y
      · simp [components, b', indicator_of_mem (show y ∈ {y | r ≤ s y} from hy)]
      · simp [components, b', indicator_of_notMem (show y ∉ {y | r ≤ s y} from hy)]
    simp only [h1, enorm_indicator_eq_indicator_enorm]
    exact ((ha.sub h.isConnection) i).1.continuous.enorm.measurable.indicator hr'
  have h1 : eLpNorm (fun y => ((12 * (D + m) : ℝ≥0) : ℝ≥0∞) * ‖b' y‖ₑ) 2 (frameVolume e) ≤
      (12 * (D + m) : ℝ≥0) * eLpNorm b' 2 (frameVolume e) :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun y => le_rfl) 2
  have h2 : eLpNorm (fun y => 2 * P.majorant.toFun (formSize (components b')) y) 2
      (frameVolume e) ≤ (8 * P.majorant.bound : ℝ≥0) * eLpNorm b' 2 (frameVolume e) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := 2)
      (g := P.majorant.toFun (formSize (components b'))) (ae_of_all _ fun y => le_rfl) 2).trans ?_
    refine (mul_le_mul' le_rfl ((P.majorant.eLpNorm_le hb one_le_two).trans
      (mul_le_mul' le_rfl (eLpNorm_formSize_le b' 2 _)))).trans_eq ?_
    push_cast
    ring
  refine (eLpNorm_mono_enorm fun y => (key y).trans_eq (enorm_eq_self _).symm).trans ?_
  refine (eLpNorm_add_le (hb'.enorm.const_mul _).aestronglyMeasurable
    ((P.majorant.measurable hb).const_mul _).aestronglyMeasurable one_le_two).trans
      ((add_le_add h1 h2).trans_eq ?_)
  rw [← add_mul, ← ENNReal.coe_add]

/-- **The connection after the change** is close to `a`, and it almost solves the equation. -/
theorem eventually_eLpNorm_le (ht : IsTwist e q) (hs : IsNeckTimeFunction G e s)
    (hP : P.IsLocalOver fun y => max 0 (s y)) (ha : IsConnection I q a)
    (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r in atTop, eLpNorm (toForm (truncate s r x a - a)) 2 (frameVolume e) ≤ ε ∧
      eLpNorm (toForm (truncate s r x a - a)) 4 (frameVolume e) ≤ ε ∧
      eLpNorm (selfDualForm (selfDualCurvature he (truncate s r x a) +
        P.toFun (truncate s r x a))) 2 (frameVolume e) ≤ ε := by
  obtain ⟨K, hK⟩ := h.eLpNorm_selfDualForm_truncate_le ht hs hP ha ha0
  have hsc : Continuous s := hs.contMDiff.continuous
  have h2 := h.tendsto_eLpNorm_indicator hsc (.inl rfl)
  have h4 := h.tendsto_eLpNorm_indicator hsc (.inr rfl)
  have h3 := ENNReal.Tendsto.const_mul (a := K) h2 (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h3
  filter_upwards [h2.eventually_le_const hε, h4.eventually_le_const hε, h3.eventually_le_const hε,
    eventually_gt_atTop 1] with r hr2 hr4 hr3 hr
  exact ⟨(eLpNorm_mono (norm_toForm_truncate_sub_le x a r)).trans hr2,
    (eLpNorm_mono (norm_toForm_truncate_sub_le x a r)).trans hr4, (hK r hr).trans hr3⟩

/-- The connection after the change is near `a`. -/
theorem isNear_truncate (hs : IsNeckTimeFunction G e s) (ha : IsConnection I q a) (hr : 0 < r) :
    IsNear e (truncate s r x a) a := by
  obtain ⟨m, hm⟩ := h.exists_norm_le
  have h1 : ∀ y, ‖toForm (truncate s r x a - a) y‖ ≤
      ‖{y | 0 < s y}.indicator (toForm (a - x)) y‖ := fun y => by
    refine (norm_toForm_truncate_sub_le x a r y).trans ?_
    exact norm_indicator_le_of_subset (fun y (hy : r ≤ s y) => hr.trans_le hy) _ y
  refine ⟨h.memLp.of_le ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (((isConnection_truncate hs h.isConnection ha r).sub ha) i).1.continuous)).aestronglyMeasurable
    (ae_of_all _ h1), m, fun y => (h1 y).trans ?_⟩
  by_cases hy : 0 < s y
  · rw [indicator_of_mem (by exact hy)]
    exact hm y hy
  · rw [indicator_of_notMem (by exact hy), norm_zero]
    exact m.coe_nonneg

/-- **The constants of the estimates** after the change are bounded. -/
theorem exists_isSliceBound [T2Space M] (hs : IsNeckTimeFunction G e s) (ht : IsTwist e q)
    (hP : P.IsLocalOver fun y => max 0 (s y)) (ha : IsConnection I q a)
    (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {T : ℝ≥0} (hT : IsSliceBound he P a T) :
    ∃ T' : ℝ≥0, ∀ᶠ r in atTop, IsSliceBound he P (truncate s r x a) T' := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨m, hm⟩ := h.exists_norm_le
  lift D to ℝ≥0 using hD0
  set δ : ℝ≥0 := (4 * ((S + 1) * (T ^ 2 + 1)))⁻¹
  have hδ : 0 < δ := by positivity
  refine ⟨2 * T + 32 * m + P.bound + 4 * (D + m) * m, ?_⟩
  filter_upwards [h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hδ),
    eventually_gt_atTop 1] with r hr1 hr'
  have hr : 0 < r := one_pos.trans hr'
  have hb : ∀ y, ‖toForm (truncate s r x a - a) y‖ ≤ m := fun y => by
    refine (norm_toForm_truncate_sub_le x a r y).trans ?_
    by_cases hy : r ≤ s y
    · rw [indicator_of_mem (by exact hy)]
      exact hm y (hr.trans_le hy)
    · rw [indicator_of_notMem (by exact hy), norm_zero]
      exact m.coe_nonneg
  have h1 : T ≤ 2 * T + 32 * m + P.bound + 4 * (D + m) * m := by
    refine le_add_right (le_add_right (le_add_right ?_))
    exact le_mul_of_one_le_left' one_le_two
  refine ⟨fun y i j k => (hT.structureFunction_le y i j k).trans h1, fun y => ?_, fun i y => ?_,
    fun f hf => ?_, hT.bound_le.trans h1⟩
  · have h2 : deformationPotential he (truncate s r x a) y =
        deformationPotential he a y + formBracket (toForm (truncate s r x a - a) y) := by
      have h3 : (WithLp.toLp 2 fun i => truncate s r x a i y : FormSpace) =
          (WithLp.toLp 2 fun i => a i y) + toForm (truncate s r x a - a) y := by
        ext i : 1
        exact (add_sub_cancel _ _).symm
      rw [deformationPotential_eq he (truncate s r x a), deformationPotential_eq he a, h3, map_add,
        add_assoc]
    have h3 : ‖formBracket (toForm (truncate s r x a - a) y)‖ ≤ 32 * m :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        refine (norm_formBracket_le _ _).trans ?_
        rw [← mul_assoc]
        gcongr
        exact hb y
    have h4 := norm_add_le (deformationPotential he a y)
      (formBracket (toForm (truncate s r x a - a) y))
    rw [h2]
    refine h4.trans ((add_le_add (hT.potential_le y) h3).trans ?_)
    rw [← NNReal.coe_ofNat, ← NNReal.coe_mul, ← NNReal.coe_add, NNReal.coe_le_coe]
    refine le_add_right (le_add_right (add_le_add ?_ le_rfl))
    exact le_mul_of_one_le_left' one_le_two
  · rcases lt_or_ge (s y) r with hy | hy
    · rw [selfDualCurvature_truncate he hs.contMDiff.continuous x a hy]
      exact (hT.curvature_le i y).trans h1
    · have hy0 := hr.trans_le hy
      have h2 := norm_selfDualCurvature_interpolate_sub_le (he := he) (D := D) h.isConnection ha
        ((contDiff_stepCutoff r).comp_contMDiff hs.contMDiff)
        ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩
        (abs_frameDeriv_stepCutoff_le hs hD r · y) (hm y hy0) i
      set v := stepCutoff r (s y)
      have h3 : ‖selfDualCurvature he x i y‖ ≤ P.bound := by
        rw [eq_neg_of_add_eq_zero_left (h.selfDualCurvature_add i y (hr'.trans_le hy)), norm_neg]
        have h4 := (Finset.single_le_sum (f := fun i => ‖P.toFun x i y‖ₑ) (fun _ _ => bot_le)
          (Finset.mem_univ i)).trans (P.formSize_le y h.isConnection)
        exact_mod_cast h4
      have h4 : ‖(1 - v) • selfDualCurvature he x i y + v • selfDualCurvature he a i y‖ ≤
          P.bound + T := by
        have h5 := stepCutoff_nonneg r (s y)
        have h6 := stepCutoff_le_one r (s y)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h6)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h3
        · rw [norm_smul, Real.norm_of_nonneg h5]
          exact (mul_le_of_le_one_left (norm_nonneg _) h6).trans (hT.curvature_le i y)
      refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h4 (h2.trans
        (mul_le_mul_of_nonneg_left (hm y hy0) (by positivity)))).trans ?_)
      push_cast
      linarith [T.coe_nonneg, m.coe_nonneg]
  · have h2 : 4 * (δ * ((S + 1) * (T ^ 2 + 1))) ≤ 1 := by
      rw [mul_left_comm]
      exact (inv_mul_cancel₀ (by positivity)).le
    refine ((hT.hasGap.of_near he hS ha (isConnection_truncate hs h.isConnection ha r) hr1.2.1
      h2) f hf).trans (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl)
    exact le_add_right (le_add_right (le_add_right le_rfl))

end HasEndLimit

end FurtherProofs.PropertyP
