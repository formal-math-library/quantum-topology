import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Constant
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Gap
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.MeanValue
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PeakFunction

/-!
# Sections of a positive line bundle with prescribed values near a point

Near a point the peak function of the potential gives a holomorphic frame of the line bundle whose
norm has a strict maximum there. The product of its `k`-th power, a holomorphic function and a
cut-off function has a `∂̄`-derivative that is exponentially small in `k`. By the spectral gap it is
close to a holomorphic section, which so has prescribed values near the point and is exponentially
small away from it.

## Main results

* `FurtherTheory.Faithful.PositiveLine.exists_norm_sq_le`: the bound of a holomorphic section by
  its mean square.
* `FurtherTheory.Faithful.PositiveLine.exists_quasimode`: the smooth sections.
* `FurtherTheory.Faithful.PositiveLine.exists_section_sq_le`: the holomorphic sections.
-/

open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} {k : ℕ}

/-- The square norm of a section in a chart. -/
theorem norm_sq_eq {f : P → ℂ} (hf : f ∈ L.smoothSections k) {x : M} {p : P}
    (hp : L.proj p ∈ (L.chart x).source) :
    ‖f p‖ ^ 2 = ‖L.coeff k f x (L.chart x (L.proj p))‖ ^ 2 *
      Real.exp (-(k * L.weight x (L.chart x (L.proj p)))) := by
  rw [hf.1 x p hp, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, L.norm_frame x p hp,
    ← Real.exp_nat_mul, mul_neg]

/-- The square norm of a section is the product of the section with itself. -/
theorem inner_self_eq (f : P → ℂ) (p : M) : L.inner f f p = (‖f (L.lift p)‖ ^ 2 : ℝ) := by
  rw [inner, Complex.mul_conj', Complex.ofReal_pow]

/-- The square norm of a smooth section is continuous. -/
theorem continuous_norm_sq {f : P → ℂ} (hf : f ∈ L.smoothSections k) :
    Continuous fun p => ‖f (L.lift p)‖ ^ 2 := by
  have h := Complex.continuous_re.comp (L.continuous_inner hf hf)
  refine h.congr fun p => ?_
  rw [Function.comp_apply, inner_self_eq, Complex.ofReal_re]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The integral over a compact part of a chart. -/
theorem Density.setIntegral_image (ν : L.Density) (x : M) {B : Set (Fin m → ℂ)} (hB : IsCompact B)
    (hBx : B ⊆ (L.chart x).target) {h : M → ℝ} (hh : Continuous h) :
    ∫ p in (L.chart x).symm '' B, h p ∂ν.measure =
      ∫ z in B, Real.exp (ν.log x z) * h ((L.chart x).symm z) := by
  have hK : IsClosed ((L.chart x).symm '' B) :=
    (hB.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hBx)).isClosed
  have h1 := ν.integral_eq x (h := ((L.chart x).symm '' B).indicator fun p => (h p : ℂ))
    ((Complex.continuous_ofReal.comp hh).aestronglyMeasurable.indicator hK.measurableSet)
    fun p hp => indicator_of_notMem (by
      rintro ⟨z, hz, rfl⟩
      exact hp ((L.chart x).map_target (hBx hz))) _
  have h2 : ∫ z in (L.chart x).target, (Real.exp (ν.log x z) : ℂ) *
      ((L.chart x).symm '' B).indicator (fun p => (h p : ℂ)) ((L.chart x).symm z) =
        ∫ z in (L.chart x).target, B.indicator (fun z =>
          ((Real.exp (ν.log x z) * h ((L.chart x).symm z) : ℝ) : ℂ)) z := by
    refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z hz => ?_
    by_cases hzB : z ∈ B
    · simp only [indicator_of_mem hzB, indicator_of_mem (mem_image_of_mem (L.chart x).symm hzB),
        Complex.ofReal_mul]
    · have h3 : (L.chart x).symm z ∉ (L.chart x).symm '' B := by
        rintro ⟨w, hw, hwz⟩
        exact hzB ((L.chart x).symm.injOn (hBx hw) hz hwz ▸ hw)
      simp [hzB, h3]
  rw [h2, integral_indicator hK.measurableSet, setIntegral_indicator hB.isClosed.measurableSet,
    inter_eq_right.2 hBx] at h1
  exact Complex.ofReal_injective (integral_ofReal.symm.trans (h1.trans integral_ofReal))

/-- Near a point the square norm of a section that is holomorphic there is at most its mean square,
up to a factor that grows slowly with the power. -/
theorem exists_norm_sq_le [CompactSpace M] (ν : L.Density) (x : M) {V : Set M} (hV : V ∈ 𝓝 x)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ (k : ℕ), ∀ r ∈ L.smoothSections k,
      (∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ V →
        DifferentiableAt ℂ (L.coeff k r x) z) →
      ∀ p, L.proj p = y →
        ‖r p‖ ^ 2 ≤ C * Real.exp (k * η) * ∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := by
  set z₀ := L.chart x x with hz₀
  have hx := L.mem_source x
  have hzt := (L.chart x).map_source hx
  have hn := (L.chart x).open_target.mem_nhds hzt
  have hsymm : Tendsto (L.chart x).symm (𝓝 z₀) (𝓝 x) := by
    have h := (L.chart x).continuousOn_symm.continuousAt hn
    rwa [ContinuousAt, (L.chart x).left_inv hx] at h
  -- a ball on which the potential and the density change little
  have hw : ∀ᶠ z in 𝓝 z₀, |L.weight x z - L.weight x z₀| < η / 2 :=
    (((L.contDiffOn_weight x).contDiffAt hn).continuousAt.eventually
      (Metric.ball_mem_nhds _ (half_pos hη))).mono fun z hz => hz
  have hl : ∀ᶠ z in 𝓝 z₀, ν.log x z₀ - 1 < ν.log x z :=
    ((ν.contDiffOn_log x).contDiffAt hn).continuousAt.eventually_const_lt (sub_one_lt _)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hw.and hl).and ((hsymm.eventually hV).and hn))
  set c := volume.real (Metric.ball z₀ (R / 2)) with hc
  have hc0 : 0 < c := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (half_pos hR)).ne'
    measure_ball_lt_top.ne
  refine ⟨Real.exp (1 - ν.log x z₀) / c, ?_⟩
  filter_upwards [(L.chart x).open_source.mem_nhds hx, ((L.chart x).continuousAt hx).eventually
    (Metric.ball_mem_nhds _ (half_pos hR))] with y hyx hy k r hr hV p hp
  subst hp
  set z := L.chart x (L.proj p) with hz
  set v := L.coeff k r x with hv
  have hzR : Metric.closedBall z (R / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.1 hy])
  have hvd : DifferentiableOn ℂ v (Metric.ball z₀ R) := fun w hw =>
    have h := (hball (Metric.ball_subset_closedBall hw)).2
    (hV w h.2 h.1).differentiableWithinAt
  have hBt : Metric.closedBall z₀ R ⊆ (L.chart x).target := fun w hw => (hball hw).2.2
  have hBc : IsCompact (Metric.closedBall z₀ R) := isCompact_closedBall z₀ R
  have hvc : ContinuousOn (fun w => ‖v w‖ ^ 2) (Metric.closedBall z₀ R) :=
    ((hr.2 x).continuousOn.mono hBt).norm.pow 2
  have hrc := continuous_norm_sq hr
  have hlog : ContinuousOn (fun w => Real.exp (ν.log x w) * ‖r (L.lift ((L.chart x).symm w))‖ ^ 2)
      (Metric.closedBall z₀ R) :=
    ((ν.contDiffOn_log x).continuousOn.mono hBt).rexp.mul
      (hrc.comp_continuousOn ((L.chart x).continuousOn_symm.mono hBt))
  have hwz := (hball (Metric.ball_subset_closedBall (hzR (Metric.mem_closedBall_self
    (half_pos hR).le)))).1.1
  set b := Real.exp (k * (L.weight x z + η) + (1 - ν.log x z₀))
  have h1 : c * ‖v z‖ ^ 2 ≤ b * ∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := by
    calc c * ‖v z‖ ^ 2 = volume.real (Metric.ball z (R / 2)) * ‖v z‖ ^ 2 := by
          rw [hc, Measure.real, Measure.real, Measure.addHaar_ball_center,
            ← Measure.addHaar_ball_center volume z]
      _ ≤ ∫ w in Metric.ball z (R / 2), ‖v w‖ ^ 2 :=
          measureReal_ball_mul_norm_sq_le volume Metric.isOpen_ball hzR hvd
      _ ≤ ∫ w in Metric.closedBall z₀ R, ‖v w‖ ^ 2 := by
          refine setIntegral_mono_set (hvc.integrableOn_compact hBc)
            (ae_of_all _ fun w => sq_nonneg _) (LE.le.eventuallyLE ?_)
          exact Metric.ball_subset_closedBall.trans (hzR.trans Metric.ball_subset_closedBall)
      _ ≤ ∫ w in Metric.closedBall z₀ R, b * (Real.exp (ν.log x w) *
            ‖r (L.lift ((L.chart x).symm w))‖ ^ 2) := by
          refine setIntegral_mono_on (hvc.integrableOn_compact hBc)
            ((hlog.integrableOn_compact hBc).const_mul b) measurableSet_closedBall fun w hw => ?_
          have hws : L.proj (L.lift ((L.chart x).symm w)) ∈ (L.chart x).source := by
            rw [proj_lift]; exact (L.chart x).map_target (hBt hw)
          have h1 := norm_sq_eq hr hws
          rw [proj_lift, (L.chart x).right_inv (hBt hw)] at h1
          have h5 : b * (Real.exp (ν.log x w) * (‖v w‖ ^ 2 * Real.exp (-(k * L.weight x w)))) =
              ‖v w‖ ^ 2 * Real.exp (k * (L.weight x z + η) + (1 - ν.log x z₀) + ν.log x w +
                -(k * L.weight x w)) := by
            rw [Real.exp_add _ (-(k * L.weight x w)), Real.exp_add _ (ν.log x w)]
            ring
          rw [h1, h5]
          refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
          have h2 := (hball hw).1
          have h3 : L.weight x w ≤ L.weight x z + η := by
            linarith [le_abs_self (L.weight x w - L.weight x z₀), h2.1,
              neg_abs_le (L.weight x z - L.weight x z₀)]
          have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)
          linarith [h2.2]
      _ = b * ∫ p in (L.chart x).symm '' Metric.closedBall z₀ R, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := by
          rw [integral_const_mul, ν.setIntegral_image x hBc hBt hrc]
      _ ≤ b * ∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := by
          refine mul_le_mul_of_nonneg_left (setIntegral_le_integral
            (hrc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ fun p => sq_nonneg _)) (Real.exp_nonneg _)
  rw [norm_sq_eq hr hyx, ← hz, ← hv]
  calc ‖v z‖ ^ 2 * Real.exp (-(k * L.weight x z)) ≤
        b * (∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure) / c * Real.exp (-(k * L.weight x z)) := by
        gcongr
        rwa [le_div_iff₀' hc0]
    _ = _ := by
        have h2 : b * Real.exp (-(k * L.weight x z)) =
            Real.exp (1 - ν.log x z₀) * Real.exp (k * η) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination (∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure) / c * h2

/-- On a compact set the square norm of a section that is holomorphic near the set is at most its
mean square, up to a factor that grows slowly with the power. -/
theorem exists_forall_norm_sq_le [CompactSpace M] (ν : L.Density) {K V : Set M} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ (k : ℕ),
      ∀ r ∈ L.smoothSections k, (∀ x, ∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ V →
        DifferentiableAt ℂ (L.coeff k r x) z) →
      ∀ p, L.proj p ∈ K →
        ‖r p‖ ^ 2 ≤ C * Real.exp (k * η) * ∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := by
  refine hK.induction_on ⟨0, fun k r _ _ p hp => hp.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun k r hr
    hrV p hp => hC k r hr hrV p (hst hp)⟩) (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun k r hr hrV p
    hp => ?_⟩) fun x hx => ?_
  · have h0 : 0 ≤ ∫ p, ‖r (L.lift p)‖ ^ 2 ∂ν.measure := integral_nonneg fun p => sq_nonneg _
    rcases hp with hp | hp
    · refine (hC k r hr hrV p hp).trans ?_
      gcongr
      exact le_max_left C D
    · refine (hD k r hr hrV p hp).trans ?_
      gcongr
      exact le_max_right C D
  · obtain ⟨C, hC⟩ := exists_norm_sq_le ν x (hV.mem_nhds (hKV hx)) hη
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun k r hr hrV p hp => hp k r hr (hrV x) p rfl⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- The square norm of `∂̄f` for a section whose coefficient in a chart is the product of a function
with compact support and a holomorphic function. -/
theorem exists_dbarInner_ofCoeff_le [CompactSpace M] (x : M) {χ : (Fin m → ℂ) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (L.chart x).target) :
    ∃ D : ℝ, ∀ (k : ℕ) (G : (Fin m → ℂ) → ℂ) (A : ℝ), 0 ≤ A → Differentiable ℂ G →
      (∀ z ∈ tsupport χ, ¬ χ =ᶠ[𝓝 z] 1 → ‖G z‖ ^ 2 * Real.exp (-(k * L.weight x z)) ≤ A) →
        ∀ p, (L.dbarInner k (L.ofCoeff k x fun z => χ z * G z)
          (L.ofCoeff k x fun z => χ z * G z) p).re ≤ A * D := by
  have hχm := L.ofCoeff_mem_smoothSections 0 x hχ hχc hχs
  have hc : Continuous (L.dbarInner 0 (L.ofCoeff 0 x χ) (L.ofCoeff 0 x χ)) :=
    (L.isField_grad 0 hχm).continuous_fieldInner hχm
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨D, fun k G A hA hG hGA p => ?_⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x (mem_univ x))
  have hGr : Differentiable ℝ G := hG.restrictScalars ℝ
  have hGs : ContDiff ℝ ∞ G := contDiffOn_univ.1
    ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_univ
      hG.differentiableOn).restrict_scalars ℝ)
  set v : (Fin m → ℂ) → ℂ := fun z => χ z * G z with hv
  have hvs : tsupport v ⊆ tsupport χ := tsupport_mul_subset_left
  have hf := L.ofCoeff_mem_smoothSections k x (hχ.mul hGs) hχc.mul_right (hvs.trans hχs)
  set f := L.ofCoeff k x v with hfdef
  by_cases hp : p ∈ (L.chart x).symm '' tsupport χ
  · obtain ⟨z, hz, rfl⟩ := hp
    have hzt := hχs hz
    have hn := (L.chart x).open_target.mem_nhds hzt
    have hpx := (L.chart x).map_target hzt
    have h1 : L.coeff k f x =ᶠ[𝓝 z] v := by
      filter_upwards [hn] with w hw using L.coeff_ofCoeff k x v hw
    have h2 : L.coeff 0 (L.ofCoeff 0 x χ) x =ᶠ[𝓝 z] χ := by
      filter_upwards [hn] with w hw using L.coeff_ofCoeff 0 x χ hw
    have hχz : DifferentiableAt ℝ χ z := (hχ.differentiable (by simp)) z
    have h3 : ∀ c : Fin m, dBar (Pi.single c 1) v z = G z * dBar (Pi.single c 1) χ z := fun c => by
      rw [hv, dBar, wirtinger_mul hχz (hGr z), show wirtinger Complex.I _ G z = 0 from
        dBar_eq_zero (hG z) _, mul_zero, add_zero, mul_comm]
    have h4 : dbarGrad (L.weight x) v z = G z • dbarGrad (L.weight x) χ z := by
      rw [dbarGrad, dbarGrad, ← Matrix.mulVec_smul]
      exact congrArg _ (funext h3)
    have h5 : dbarPairing (L.weight x) v v z =
        (‖G z‖ ^ 2 : ℝ) * dbarPairing (L.weight x) χ χ z := by
      rw [dbarPairing, dbarPairing, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h4, h3, map_mul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    have hpair : ∀ {u u' : (Fin m → ℂ) → ℂ}, u =ᶠ[𝓝 z] u' →
        dbarPairing (L.weight x) u u z = dbarPairing (L.weight x) u' u' z := fun h => by
      simp only [dbarPairing, dbarGrad_congr h, dBar, wirtinger_congr h]
    have h6 := hD ((L.chart x).symm z) (mem_univ _)
    rw [L.dbarInner_eq 0 hχm hχm hpx, (L.chart x).right_inv hzt, hpair h2, Nat.cast_zero, zero_mul,
      neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h6
    rw [L.dbarInner_eq k hf hf hpx, (L.chart x).right_inv hzt, hpair h1, h5, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_comm (Real.exp _)]
    by_cases h1z : χ =ᶠ[𝓝 z] 1
    · have h7 : dbarPairing (L.weight x) χ χ z = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [dBar, wirtinger_congr h1z, show wirtinger Complex.I _ (1 : (Fin m → ℂ) → ℂ) z = 0 from
          dBar_eq_zero (differentiableAt_const 1) _, map_zero, mul_zero]
      rw [h7, Complex.zero_re, mul_zero]
      exact mul_nonneg hA hD0
    · exact mul_le_mul (hGA z hz h1z) ((Complex.re_le_norm _).trans h6) (Complex.nonneg_iff.1
        (dbarPairing_self_nonneg (L.posDef_levi x z hzt))).1 hA
  · have hK : IsClosed ((L.chart x).symm '' tsupport χ) :=
      (hχc.isCompact.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hχs)).isClosed
    have h1 : L.dbarInner k f f p = 0 := fieldInner_eq_zero (L.grad k f) (by
      filter_upwards [hK.isOpen_compl.mem_nhds hp] with q hq
      refine L.ofCoeff_eq_zero k x fun h => hq ?_
      rw [proj_lift] at h
      exact image_mono hvs h)
    rw [h1, Complex.zero_re]
    exact mul_nonneg hA hD0

omit [MeasurableSpace M] [BorelSpace M] in
/-- Smooth sections with prescribed values near a point, support in a neighbourhood and small
`∂̄`-derivative. -/
theorem exists_quasimode [CompactSpace M] (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ e χ : (Fin m → ℂ) → ℂ, Differentiable ℂ e ∧
      2 * (e (L.chart x x)).re = L.weight x (L.chart x x) ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ (L.chart x).target ∧ (L.chart x).symm '' tsupport χ ⊆ interior U ∧
          χ =ᶠ[𝓝 (L.chart x x)] 1 ∧ ∃ δ > 0, ∀ g : (Fin m → ℂ) → ℂ, Differentiable ℂ g →
            ∃ N : ℝ, ∀ (k : ℕ) (p : M),
              (L.dbarInner k (L.ofCoeff k x fun z => χ z * (g z * Complex.exp (k * e z)))
                (L.ofCoeff k x fun z => χ z * (g z * Complex.exp (k * e z))) p).re ≤
                  N * Real.exp (-(k * δ)) := by
  set z₀ := L.chart x x with hz₀
  have hx := L.mem_source x
  have hzt := (L.chart x).map_source hx
  have hn := (L.chart x).open_target.mem_nhds hzt
  have hsymm : Tendsto (L.chart x).symm (𝓝 z₀) (𝓝 x) := by
    have h := (L.chart x).continuousOn_symm.continuousAt hn
    rwa [ContinuousAt, (L.chart x).left_inv hx] at h
  have hφ := (L.contDiffOn_weight x).contDiffAt hn
  obtain ⟨q, hq, hq0, hqφ⟩ := exists_re_lt hφ (L.posDef_levi x z₀ hzt)
  -- a cut-off function
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hqφ).and ((hsymm.eventually (interior_mem_nhds.2 hU)).and hn))
  let χ : ContDiffBump z₀ := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hχ1 : ∀ z ∈ Metric.ball z₀ (ρ / 2), (fun z => (χ z : ℂ)) =ᶠ[𝓝 z] 1 := fun z hz =>
    (χ.eventuallyEq_one_of_mem_ball hz).mono fun w hw => by simp [hw]
  have hχs : tsupport (fun z => (χ z : ℂ)) ⊆ Metric.closedBall z₀ ρ :=
    (tsupport_comp_subset Complex.ofReal_zero χ).trans χ.tsupport_eq.subset
  have hχc : HasCompactSupport fun z => (χ z : ℂ) :=
    χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ : ContDiff ℝ ∞ fun z => (χ z : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχt : tsupport (fun z => (χ z : ℂ)) ⊆ (L.chart x).target := fun z hz =>
    (hball (hχs hz)).2.2
  -- the exponent of decay
  have hshell : IsCompact (Metric.closedBall z₀ ρ \ Metric.ball z₀ (ρ / 2)) :=
    (isCompact_closedBall z₀ ρ).diff Metric.isOpen_ball
  obtain ⟨δ, hδ, hδφ⟩ := hshell.exists_forall_le' (f := fun z => L.weight x z - (q z).re) (a := 0)
    (((L.contDiffOn_weight x).continuousOn.mono fun z hz => (hball hz.1).2.2).sub
      (Complex.continuous_re.comp hq.continuous).continuousOn) fun z hz =>
        sub_pos.2 ((hball hz.1).1 fun h => hz.2 (by
          rw [mem_singleton_iff.1 h]; exact Metric.mem_ball_self (half_pos hρ)))
  have he : Differentiable ℂ fun z => q z / 2 := by
    simpa only [div_eq_mul_inv] using hq.mul_const (2 : ℂ)⁻¹
  refine ⟨fun z => q z / 2, fun z => χ z, he, ?_, hχ, hχc, hχt, ?_,
    hχ1 z₀ (Metric.mem_ball_self (half_pos hρ)), δ, hδ, fun g hg => ?_⟩
  · rw [← hq0, Complex.div_ofNat_re]
    ring
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball (hχs hz)).2.1
  · obtain ⟨S, hS⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    obtain ⟨D, hD⟩ := L.exists_dbarInner_ofCoeff_le x hχ hχc hχt
    refine ⟨S ^ 2 * D, fun k p => (hD k (fun z => g z * Complex.exp (k * (q z / 2)))
      (S ^ 2 * Real.exp (-(k * δ))) (by positivity)
        (hg.mul (he.const_mul (k : ℂ)).cexp) (fun z hz hz1 => ?_) p).trans_eq
        (by ring)⟩
    have hzB := hχs hz
    have h1 := hδφ z ⟨hzB, fun h => hz1 (hχ1 z h)⟩
    have h2 : ‖Complex.exp (k * (q z / 2))‖ ^ 2 = Real.exp (k * (q z).re) := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      simp
      ring
    rw [norm_mul, mul_pow, h2, mul_assoc, ← Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
    gcongr
    · exact hS z hzB
    · linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The coefficient of a section relative to a power of another frame. -/
theorem norm_coeff_mul_exp_sq {r : P → ℂ} (hr : r ∈ L.smoothSections k) {x : M} {z : Fin m → ℂ}
    (hz : z ∈ (L.chart x).target) (a : ℂ) :
    ‖L.coeff k r x z * Complex.exp (-(k * a))‖ ^ 2 = ‖r (L.lift ((L.chart x).symm z))‖ ^ 2 *
      Real.exp (k * (L.weight x z - 2 * a.re)) := by
  have hzs : L.proj (L.lift ((L.chart x).symm z)) ∈ (L.chart x).source := by
    rw [proj_lift]; exact (L.chart x).map_target hz
  have h2 := norm_sq_eq hr hzs
  rw [proj_lift, (L.chart x).right_inv hz] at h2
  rw [h2, norm_mul, mul_pow, mul_assoc, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  simp
  ring

/-- Smooth sections of a large power are close to holomorphic ones up to the size of their
`∂̄`-derivative. -/
theorem Density.eventually_exists_integral_le [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (ν : L.Density) : ∀ᶠ k : ℕ in atTop, ∀ f ∈ L.smoothSections k, ∃ s ∈ L.holomorphicSections k,
      ∫ p, ‖(f - s) (L.lift p)‖ ^ 2 ∂ν.measure ≤ ∫ p, (L.dbarInner k f f p).re ∂ν.measure := by
  obtain ⟨C, hC⟩ := ν.exists_forall_posSemidef
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C + 1)] with k hk f hf
  obtain ⟨s, hs, h⟩ := exists_mul_integral_inner_le ν hf zero_le_one (hC (k - 1) (by linarith))
  refine ⟨s, hs, ?_⟩
  have h1 : Continuous (L.dbarInner k f f) := (L.isField_grad k hf).continuous_fieldInner hf
  have h2 : ∫ p, (L.dbarInner k f f p).re ∂ν.measure = (∫ p, L.dbarInner k f f p ∂ν.measure).re :=
    integral_re (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have h3 : (∫ p, L.inner (f - s) (f - s) p ∂ν.measure).re =
      ∫ p, ‖(f - s) (L.lift p)‖ ^ 2 ∂ν.measure := by
    simp only [inner_self_eq]
    exact congrArg Complex.re integral_ofReal
  rwa [h2, ← h3, ← one_mul (Complex.re _)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Sections with prescribed values near a point** that are small away from it, with an
exponential bound for the errors. -/
theorem exists_section_sq_le [CompactSpace M] [IsManifold (𝓡 n) ∞ M] (L : PositiveLine n m M P)
    (x : M) {U : Set M} (hU : U ∈ 𝓝 x) : ∃ e : (Fin m → ℂ) → ℂ, Differentiable ℂ e ∧
      2 * (e (L.chart x x)).re = L.weight x (L.chart x x) ∧ ∃ R > 0,
        Metric.ball (L.chart x x) R ⊆ (L.chart x).target ∧ ∃ δ > 0,
          ∀ g : (Fin m → ℂ) → ℂ, Differentiable ℂ g → ∃ N : ℝ, ∀ᶠ k : ℕ in atTop,
            ∃ s ∈ L.holomorphicSections k, (∀ z ∈ Metric.ball (L.chart x x) R,
              ‖L.coeff k s x z * Complex.exp (-(k * e z)) - g z‖ ^ 2 ≤ N * Real.exp (-(k * δ))) ∧
                ∀ p, L.proj p ∉ U → ‖s p‖ ^ 2 ≤ N * Real.exp (-(k * δ)) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨ν, -⟩ := L.exists_kahler_density (Φ := fun _ => 0) contMDiff_const
  obtain ⟨e, χ, he, he0, hχ, hχc, hχt, hχU, hχ1, δ, hδ, hg⟩ := L.exists_quasimode x hU
  set z₀ := L.chart x x with hz₀
  have hx := L.mem_source x
  have hzt := (L.chart x).map_source hx
  have hn := (L.chart x).open_target.mem_nhds hzt
  have hsymm : Tendsto (L.chart x).symm (𝓝 z₀) (𝓝 x) := by
    have h := (L.chart x).continuousOn_symm.continuousAt hn
    rwa [ContinuousAt, (L.chart x).left_inv hx] at h
  -- the bounds for sections that are holomorphic near the point and away from the support
  have hV₁ : {y | y ∈ (L.chart x).source ∧ χ =ᶠ[𝓝 (L.chart x y)] 1} ∈ 𝓝 x := by
    filter_upwards [(L.chart x).open_source.mem_nhds hx,
      ((L.chart x).continuousAt hx).eventually hχ1.eventually_nhds] with y hy hy' using ⟨hy, hy'⟩
  obtain ⟨C₁, hC₁⟩ := exists_norm_sq_le ν x hV₁ (div_pos hδ four_pos)
  have hK : IsClosed ((L.chart x).symm '' tsupport χ) :=
    (hχc.isCompact.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hχt)).isClosed
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_sq_le ν isOpen_interior.isClosed_compl.isCompact
    hK.isOpen_compl (compl_subset_compl.2 hχU) (div_pos hδ four_pos)
  -- the radius
  have hdif : ∀ᶠ z in 𝓝 z₀, L.weight x z - 2 * (e z).re < δ / 4 := by
    refine (((L.contDiffOn_weight x).contDiffAt hn).continuousAt.sub (continuousAt_const.mul
      (Complex.continuous_re.comp he.continuous).continuousAt)).eventually_lt_const ?_
    show L.weight x z₀ - 2 * (e z₀).re < δ / 4
    rw [he0, sub_self]
    exact div_pos hδ four_pos
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_ball.eventually_iff.1
    ((hdif.and hn).and ((hsymm.eventually hC₁).and hχ1.eventually_nhds))
  refine ⟨e, he, he0, R, hR, fun z hz => (hball hz).1.2, δ / 2, half_pos hδ, fun g hgd => ?_⟩
  obtain ⟨N, hN⟩ := hg g hgd
  refine ⟨(|C₁| + |C₂|) * (|N| * ν.measure.real univ),
    ν.eventually_exists_integral_le.mono fun k hk => ?_⟩
  have hG : Differentiable ℂ fun z => g z * Complex.exp (k * e z) :=
    hgd.mul (he.const_mul (k : ℂ)).cexp
  have hGs : ContDiff ℝ ∞ fun z => g z * Complex.exp (k * e z) := contDiffOn_univ.1
    ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_univ
      hG.differentiableOn).restrict_scalars ℝ)
  have hf := L.ofCoeff_mem_smoothSections k x (hχ.mul hGs) hχc.mul_right
    (tsupport_mul_subset_left.trans hχt)
  have hN' := hN k
  set f := L.ofCoeff k x fun z => χ z * (g z * Complex.exp (k * e z)) with hfdef
  obtain ⟨s, hs, hfs⟩ := hk f hf
  have hr : f - s ∈ L.smoothSections k := sub_mem hf hs.1
  have hcoeff : ∀ y z, L.coeff k (f - s) y z = L.coeff k f y z - L.coeff k s y z := fun y z => by
    simp [coeff, sub_div]
  have hI : ∫ p, ‖(f - s) (L.lift p)‖ ^ 2 ∂ν.measure ≤
      |N| * ν.measure.real univ * Real.exp (-(k * δ)) := by
    have hc : Continuous (L.dbarInner k f f) := (L.isField_grad k hf).continuous_fieldInner hf
    calc _ ≤ ∫ p, (L.dbarInner k f f p).re ∂ν.measure := hfs
      _ ≤ ∫ _, |N| * Real.exp (-(k * δ)) ∂ν.measure :=
          integral_mono ((Complex.continuous_re.comp hc).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun p =>
              (hN' p).trans (mul_le_mul_of_nonneg_right (le_abs_self N) (Real.exp_nonneg _))
      _ = _ := by
          rw [integral_const, smul_eq_mul]
          ring
  have hI0 : 0 ≤ ∫ p, ‖(f - s) (L.lift p)‖ ^ 2 ∂ν.measure := integral_nonneg fun p => sq_nonneg _
  set I := ∫ p, ‖(f - s) (L.lift p)‖ ^ 2 ∂ν.measure
  have hfin : (|C₁| + |C₂|) * Real.exp (k * (δ / 4)) * I * Real.exp (k * (δ / 4)) ≤
      (|C₁| + |C₂|) * (|N| * ν.measure.real univ) * Real.exp (-(k * (δ / 2))) := by
    have h1 : Real.exp (k * (δ / 4)) * Real.exp (-(k * δ)) * Real.exp (k * (δ / 4)) =
        Real.exp (-(k * (δ / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc _ ≤ (|C₁| + |C₂|) * Real.exp (k * (δ / 4)) *
          (|N| * ν.measure.real univ * Real.exp (-(k * δ))) * Real.exp (k * (δ / 4)) := by gcongr
      _ = _ := by
          rw [← h1]
          ring
  have hsd : ∀ y, ∀ z ∈ (L.chart y).target, DifferentiableAt ℂ (L.coeff k s y) z := fun y z hz =>
    (hs.2 y).differentiableAt ((L.chart y).open_target.mem_nhds hz)
  refine ⟨s, hs, fun z hz => ?_, fun p hp => ?_⟩
  · have hfχ : ∀ z ∈ (L.chart x).target, χ =ᶠ[𝓝 z] 1 →
        L.coeff k f x =ᶠ[𝓝 z] fun z => g z * Complex.exp (k * e z) := fun z hz hz1 => by
      filter_upwards [(L.chart x).open_target.mem_nhds hz, hz1] with w hw hw1
      rw [L.coeff_ofCoeff k x _ hw, hw1, Pi.one_apply, one_mul]
    obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hball hz
    have h1 := hz3 k (f - s) hr (fun w hw hwV => by
      rw [mem_ofPred_eq, (L.chart x).right_inv hw] at hwV
      refine ((hG w).fun_sub (hsd x w hw)).congr_of_eventuallyEq ?_
      filter_upwards [hfχ w hw hwV.2] with u hu
      rw [hcoeff, hu]) _ (L.proj_lift _)
    have h3 : L.coeff k s x z * Complex.exp (-(k * e z)) - g z =
        -(L.coeff k (f - s) x z * Complex.exp (-(k * e z))) := by
      have h4 : Complex.exp (k * e z) * Complex.exp (-(k * e z)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hcoeff, (hfχ z hz2 hz4).self_of_nhds]
      linear_combination g z * h4
    rw [h3, norm_neg, norm_coeff_mul_exp_sq hr hz2]
    refine le_trans ?_ hfin
    gcongr
    refine h1.trans ?_
    gcongr
    exact (le_abs_self C₁).trans (le_add_of_nonneg_right (abs_nonneg C₂))
  · have h1 := hC₂ k (f - s) hr (fun y z hz hzV => by
      refine (hsd y z hz).fun_neg.congr_of_eventuallyEq ?_
      filter_upwards [((L.chart y).continuousOn_symm.continuousAt
        ((L.chart y).open_target.mem_nhds hz)).eventually (hK.isOpen_compl.mem_nhds hzV)] with u hu
      rw [hcoeff, coeff, hfdef, L.ofCoeff_eq_zero k x, zero_div, zero_sub]
      rw [proj_lift]
      exact fun h => hu (image_mono tsupport_mul_subset_left h)) p
        fun h => hp (interior_subset h)
    have h2 : (f - s) p = -s p := by
      rw [Pi.sub_apply, hfdef, L.ofCoeff_eq_zero k x, zero_sub]
      exact fun h => hp (interior_subset (hχU (image_mono tsupport_mul_subset_left h)))
    rw [h2, norm_neg] at h1
    refine h1.trans (le_trans ?_ hfin)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
    gcongr
    exact (le_abs_self C₂).trans (le_add_of_nonneg_left (abs_nonneg C₁))

end FurtherTheory.Faithful.PositiveLine
