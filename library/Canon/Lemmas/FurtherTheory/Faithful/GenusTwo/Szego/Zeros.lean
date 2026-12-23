/-
The zeros of meromorphic spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Degree

/-!
# The zeros of meromorphic spinors

The number of zeros of a meromorphic spinor, less that of its poles, is at most the area of the
surface divided by `4π`.  If it is equal, the spinor spans a constant line, and the representation
is reducible.

## Main results

* `FurtherTheory.Faithful.IsMeromorphicSpinor.sum_zeroOrder_le_one`
* `FurtherTheory.Faithful.IsMeromorphicSpinor.sum_zeroOrder_nonpos`
* `FurtherTheory.Faithful.IsMeromorphicSpinor.integral_area_eq`: the area of a surface of genus two.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {u : ℂ → Fin 2 → ℂ} {χ : ℂ → ℝ} {F : Finset ℂ} {x z : ℂ}

/-- The half-plane contains `i`. -/
theorem I_mem_upperHalfPlaneSet : I ∈ upperHalfPlaneSet := by
  simp [upperHalfPlaneSet]

/-- A meromorphic function on the half-plane vanishes near all points or near none. -/
theorem eventually_eq_zero_or {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (hf : MeromorphicOn f upperHalfPlaneSet) :
    (∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, f z = 0) ∨
      ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
  refine or_iff_not_imp_left.2 fun h x hx => ?_
  push Not at h
  obtain ⟨y, hy, h⟩ := h
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x hx)).1
    (hf.meromorphicOrderAt_ne_top_of_isPreconnected convex_upperHalfPlaneSet.isPreconnected hy hx
      fun h0 => h ((meromorphicOrderAt_eq_top_iff.1 h0).mono fun _ h1 h2 => h2 h1))

/-- The components of a meromorphic vector are meromorphic. -/
theorem meromorphicAt_apply {s : ℂ → Fin 2 → ℂ} (hs : MeromorphicAt s x) (i : Fin 2) :
    MeromorphicAt (fun z => s z i) x := by
  obtain ⟨n, hn⟩ := hs
  exact ⟨n, (analyticAt_pi_iff.1 hn) i⟩

/-- The determinant of two meromorphic vectors is meromorphic. -/
theorem meromorphicAt_wedge {s t : ℂ → Fin 2 → ℂ} (hs : MeromorphicAt s x)
    (ht : MeromorphicAt t x) : MeromorphicAt (fun z => wedge (s z) (t z)) x :=
  ((meromorphicAt_apply hs 0).mul (meromorphicAt_apply ht 1)).sub
    ((meromorphicAt_apply hs 1).mul (meromorphicAt_apply ht 0))

/-- Two holomorphic functions with vanishing Wronskian are proportional. -/
theorem eventually_wronskian {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (h0 : a z ≠ 0) (hw : ∀ᶠ w in 𝓝 z, a w * deriv b w = b w * deriv a w) :
    ∀ᶠ w in 𝓝 z, a z * b w = b z * a w := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((ha.eventually_analyticAt.and
    hb.eventually_analyticAt).and ((ha.continuousAt.eventually_ne h0).and hw))
  have hd : ∀ w ∈ Metric.ball z r, HasDerivAt (fun w => b w / a w) 0 w := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hB w hw
    refine (h2.differentiableAt.hasDerivAt.div h1.differentiableAt.hasDerivAt h3).congr_deriv ?_
    rw [mul_comm (deriv b w), h4, sub_self, zero_div]
  have hc : EqOn (fun w => b w / a w) (fun _ => b z / a z) (Metric.ball z r) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
      (fun w hw => by rw [(hd w hw).deriv, deriv_const]) (Metric.mem_ball_self hr) rfl
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  have := hc hw
  simp only at this
  rw [div_eq_div_iff (hB w hw).2.1 h0] at this
  linear_combination this

/-- Two vectors with determinant zero are parallel. -/
theorem exists_eq_smul_of_wedge {v w : Fin 2 → ℂ} (hv : v ≠ 0) (h : wedge v w = 0) :
    ∃ c : ℂ, w = c • v := by
  simp only [wedge] at h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨w 1 / v 1, funext fun i => ?_⟩
    fin_cases i
    · have : w 0 = 0 := (mul_eq_zero.1 (show v 1 * w 0 = 0 by
        linear_combination -h + w 1 * h0)).resolve_left h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨w 0 / v 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

/-- Where a spinor is holomorphic and not zero its order is zero. -/
theorem zeroOrder_eq_zero (hu : AnalyticAt ℂ u x) (h0 : u x ≠ 0) : zeroOrder u x = 0 := by
  rw [zeroOrder, hu.meromorphicOrderAt_eq, hu.analyticOrderAt_eq_zero.2 h0]
  rfl

namespace IsMeromorphicSpinor

/-- **A meromorphic spinor whose line does not move spans a constant line.** -/
theorem exists_wedge_eq_zero (hu : IsMeromorphicSpinor ι ρ u)
    (h0 : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge (u z) (deriv u z) = 0) :
    ∃ v ≠ 0, ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge v (u z) = 0 := by
  have hI := I_mem_upperHalfPlaneSet
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((hu.meromorphicOn I hI).eventually_analyticAt.and
    (hu.ne_zero I hI)).and (eventually_nhdsNE_eventually_nhds_iff.2 (h0 I hI))).and
    (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hI))).exists
  have ha : ∀ i, AnalyticAt ℂ (fun w => u w i) z := fun i => (analyticAt_pi_iff.1 h1) i
  have hd : ∀ᶠ w in 𝓝 z, ∀ i, deriv (fun w => u w i) w = deriv u w i :=
    h1.eventually_analyticAt.mono fun w hw i =>
      ((hasDerivAt_pi.1 hw.differentiableAt.hasDerivAt i)).deriv
  have h5 : ∀ᶠ w in 𝓝 z, wedge (u z) (u w) = 0 := by
    by_cases h6 : u z 0 = 0
    · have h7 : u z 1 ≠ 0 := fun h7 => h2 (funext fun i => by fin_cases i <;> assumption)
      filter_upwards [eventually_wronskian (ha 1) (ha 0) h7 (by
        filter_upwards [h3, hd] with w hw hdw
        rw [hdw, hdw]
        simp only [wedge] at hw
        linear_combination -hw)] with w hw
      simp only [wedge]
      linear_combination -hw
    · filter_upwards [eventually_wronskian (ha 0) (ha 1) h6 (by
        filter_upwards [h3, hd] with w hw hdw
        rw [hdw, hdw]
        simp only [wedge] at hw
        linear_combination hw)] with w hw
      simp only [wedge]
      linear_combination hw
  have hm : MeromorphicOn (fun w => wedge (u z) (u w)) upperHalfPlaneSet := fun x hx =>
    meromorphicAt_wedge (MeromorphicAt.const _ _) (hu.meromorphicOn x hx)
  refine ⟨u z, h2, (eventually_eq_zero_or hm).resolve_right fun h => ?_⟩
  obtain ⟨w, h6, h7⟩ := ((h z h4).and (nhdsWithin_le_nhds h5)).exists
  exact h6 h7

/-- A constant line spanned by a meromorphic spinor is invariant. -/
theorem wedge_mulVec_eq_zero (hu : IsMeromorphicSpinor ι ρ u) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h0 : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge v (u z) = 0) (γ : Γ) :
    wedge v ((ρ γ).1.mulVec v) = 0 := by
  have hI := I_mem_upperHalfPlaneSet
  obtain ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ((((hu.equivariant γ I hI).and (hu.ne_zero I hI)).and
    ((h0 I hI).and ((tendsto_moebius_nhdsNE (ι γ) hI).eventually (h0 _ (moebius_mem _ hI))))).and
    (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hI))).exists
  obtain ⟨c, hc⟩ := exists_eq_smul_of_wedge hv h3
  have hc0 : c ≠ 0 := fun h => h2 (by rw [hc, h, zero_smul])
  have e : wedge v (automorphyFactor (ι γ) z • (ρ γ).1.mulVec (c • v)) =
      automorphyFactor (ι γ) z * c * wedge v ((ρ γ).1.mulVec v) := by
    rw [Matrix.mulVec_smul, smul_smul, ← one_smul ℂ v, wedge_smul_smul, one_mul, one_smul]
  rw [h1, hc, e] at h4
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (automorphyFactor_ne_zero _ h5) hc0)

/-- If the speed of the line is zero on average it is zero everywhere. -/
theorem wedge_deriv_eq_zero (hu : IsMeromorphicSpinor ι ρ u) (hχ : IsCutoff ι χ)
    (hi : Integrable fun z => χ z * lineSpeed (u z) (deriv u z))
    (h0 : ∫ z, χ z * lineSpeed (u z) (deriv u z) = 0) :
    ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge (u z) (deriv u z) = 0 := by
  have hI := I_mem_upperHalfPlaneSet
  refine (eventually_eq_zero_or fun x hx => meromorphicAt_wedge (hu.meromorphicOn x hx)
    (hu.meromorphicOn x hx).deriv).resolve_right fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (hχ.nonneg z)
    (div_nonneg (normSq_nonneg _) (sq_nonneg _))) hi).1 h0
  have h2 : χ =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [h1, ae_of_eventually_nhdsNE fun x hx => (h x hx).and (hu.ne_zero x hx)]
      with z hz hz'
    by_cases hzU : z ∈ upperHalfPlaneSet
    · refine (mul_eq_zero.1 hz).resolve_right (div_ne_zero (normSq_eq_zero.not.2 (hz' hzU).1)
        (pow_ne_zero 2 fun h3 => sum_mul_conj_ne_zero (hz' hzU).2 ?_))
      rw [mul_conj, mul_conj, ← ofReal_add, h3, ofReal_zero]
    · exact image_eq_zero_of_notMem_tsupport fun hm => hzU (hχ.tsupport_subset hm)
  have h3 := (hχ.contDiff.continuous.ae_eq_iff_eq volume continuous_const).1 h2
  have h4 := hχ.periodize_eq I hI
  simp [periodize, h3] at h4

/-- The order of a zero is the same at all translates. -/
theorem zeroOrder_moebius (hu : IsMeromorphicSpinor ι ρ u) (γ : Γ) (hx : x ∈ upperHalfPlaneSet) :
    zeroOrder u (moebius (ι γ) x) = zeroOrder u x := by
  obtain ⟨l, hl, h0, hlu⟩ := hu.exists_eq_zpow_smul hx
  have h1 := meromorphicOrderAt_comp_of_deriv_ne_zero (f := u) (analyticAt_moebius (ι γ) hx).1
    (analyticAt_moebius (ι γ) hx).2
  have ha : AnalyticAt ℂ (automorphyFactor (ι γ)) x :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hM : AnalyticAt ℂ (fun z => (ρ γ).1.mulVec (l z)) x :=
    ((Matrix.mulVecLin (ρ γ).1).toContinuousLinearMap.analyticAt _).comp hl
  have h2 : meromorphicOrderAt (u ∘ moebius (ι γ)) x = zeroOrder u x := by
    rw [meromorphicOrderAt_eq_int_iff ((hu.meromorphicOn _ (moebius_mem _ hx)).comp_analyticAt
      (analyticAt_moebius (ι γ) hx).1)]
    refine ⟨fun z => automorphyFactor (ι γ) z • (ρ γ).1.mulVec (l z), ha.smul hM,
      smul_ne_zero (automorphyFactor_ne_zero _ hx) fun h => h0
        (Matrix.eq_zero_of_mulVec_eq_zero (by
          rw [(Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2]
          exact one_ne_zero) h), ?_⟩
    filter_upwards [hu.equivariant γ x hx, hlu] with z h1 h2
    rw [Function.comp_apply, h1, h2, Matrix.mulVec_smul, smul_comm]
  rw [zeroOrder, ← h1, h2]
  rfl

/-- The zeros and poles of a meromorphic spinor form finitely many orbits. -/
theorem exists_representatives (hu : IsMeromorphicSpinor ι ρ u) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    ∃ F : Finset ℂ, (∀ x ∈ F, x ∈ upperHalfPlaneSet) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) ∧
      ∀ x ∈ upperHalfPlaneSet, zeroOrder u x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x := by
  obtain ⟨F, h1, h2, h3⟩ := FurtherTheory.Faithful.exists_representatives h hfree
    (P := {x | x ∈ upperHalfPlaneSet ∧ zeroOrder u x ≠ 0}) (fun x hx => hx.1) (fun x hx => by
      filter_upwards [(hu.meromorphicOn x hx).eventually_analyticAt, hu.ne_zero x hx]
        with z h1 h2 h3
      exact h3.2 (zeroOrder_eq_zero h1 h2)) fun γ z hz =>
        ⟨moebius_mem _ hz.1, (hu.zeroOrder_moebius γ hz.1).trans_ne hz.2⟩
  exact ⟨F, fun x hx => (h1 x hx).1, h2, fun x hx h0 => h3 x ⟨hx, h0⟩⟩

/-- A spinor of a constant line does not move its line. -/
theorem wedge_deriv_eq_zero_of_wedge (hu : IsMeromorphicSpinor ι ρ u) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h0 : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge v (u z) = 0) (hx : x ∈ upperHalfPlaneSet) :
    ∀ᶠ z in 𝓝[≠] x, wedge (u z) (deriv u z) = 0 := by
  filter_upwards [(hu.meromorphicOn x hx).eventually_analyticAt,
    eventually_nhdsNE_eventually_nhds_iff.2 (h0 x hx)] with z h1 h2
  have hd := hasDerivAt_pi.1 h1.differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun w => wedge v (u w)) (wedge v (deriv u z)) z :=
    ((hd 1).const_mul (v 0)).sub ((hd 0).const_mul (v 1))
  have h4 : wedge v (deriv u z) = 0 := by
    rw [← h3.deriv, EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) h2, deriv_const]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_wedge hv h2.self_of_nhds
  obtain ⟨d, hd⟩ := exists_eq_smul_of_wedge hv h4
  rw [hc, hd, wedge_smul_smul, wedge, mul_comm (v 0), sub_self, mul_zero]

end IsMeromorphicSpinor

/-- The area of the surface is positive. -/
theorem IsCutoff.integral_area_pos (hχ : IsCutoff ι χ) : 0 < ∫ z, χ z * (4 * z.im ^ 2)⁻¹ := by
  have h0 : ∀ z, 0 ≤ χ z * (4 * z.im ^ 2)⁻¹ := fun z => mul_nonneg (hχ.nonneg z) (by positivity)
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => ?_
  have hc : Continuous fun z : ℂ => χ z * (4 * z.im ^ 2)⁻¹ :=
    ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.mul
      (ContinuousOn.inv₀ (by fun_prop) fun z (hz : 0 < z.im) => by positivity))
      isOpen_upperHalfPlaneSet (tsupport_mul_subset_left.trans hχ.tsupport_subset)
  have h1 := (hc.ae_eq_iff_eq volume continuous_const).1 ((integral_eq_zero_iff_of_nonneg h0
    (hc.integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_right)).1 h.symm)
  have h2 : ∀ z ∈ upperHalfPlaneSet, χ z = 0 := fun z (hz : 0 < z.im) =>
    (mul_eq_zero.1 (congrFun h1 z)).resolve_right (by positivity)
  have h4 := hχ.periodize_eq I I_mem_upperHalfPlaneSet
  simp [periodize, h2 _ (moebius_mem _ I_mem_upperHalfPlaneSet)] at h4

namespace IsMeromorphicSpinor

/-- **The area of the surface** is `4π`, if it is less than `8π` and some meromorphic spinor spans a
constant line. -/
theorem integral_area_eq (hu : IsMeromorphicSpinor ι ρ u) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (h0 : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge v (u z) = 0)
    (hlt : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ < 2 * Real.pi) :
    ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi := by
  obtain ⟨F, hU, hF, hord⟩ := hu.exists_representatives h hfree
  have h1 := (hu.sum_zeroOrder h hχ hU hF hord).2
  have h2 : ∫ z, χ z * lineSpeed (u z) (deriv u z) = 0 := by
    have := hχ.smul_ae_eq (f := fun z => (lineSpeed (u z) (deriv u z) : ℂ)) (g := 0) fun x hx => by
      filter_upwards [hu.wedge_deriv_eq_zero_of_wedge hv h0 hx] with z hz
      simp [lineSpeed, hz]
    refine integral_eq_zero_of_ae (this.mono fun z hz => ?_)
    simp only [Pi.zero_apply, smul_zero, real_smul] at hz
    exact_mod_cast hz
  rw [h2, sub_zero] at h1
  have h3 := hχ.integral_area_pos
  rw [← h1] at h3 hlt ⊢
  have hπ := Real.pi_pos
  have h4 : (0 : ℝ) < ∑ x ∈ F, (zeroOrder u x : ℝ) := (mul_pos_iff_of_pos_left hπ).1 h3
  have h5 : ∑ x ∈ F, (zeroOrder u x : ℝ) < 2 := by nlinarith
  have h6 : ∑ x ∈ F, zeroOrder u x = 1 := by
    have h7 : (0 : ℤ) < ∑ x ∈ F, zeroOrder u x := by exact_mod_cast h4
    have h8 : ∑ x ∈ F, zeroOrder u x < 2 := by exact_mod_cast h5
    omega
  rw [← Int.cast_sum, h6, Int.cast_one, mul_one]

/-- A meromorphic spinor on a surface of area `4π` has at most one zero more than poles. -/
theorem sum_zeroOrder_le_one (hu : IsMeromorphicSpinor ι ρ u) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hA : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet) (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1)
    (hord : ∀ x ∈ upperHalfPlaneSet, zeroOrder u x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x) :
    ∑ x ∈ F, zeroOrder u x ≤ 1 := by
  have h1 := (hu.sum_zeroOrder h hχ hU hF hord).2
  have h2 : 0 ≤ ∫ z, χ z * lineSpeed (u z) (deriv u z) := integral_nonneg fun z =>
    mul_nonneg (hχ.nonneg z) (div_nonneg (normSq_nonneg _) (sq_nonneg _))
  have h3 : ∑ x ∈ F, (zeroOrder u x : ℝ) ≤ 1 := by
    have := Real.pi_pos
    rw [hA] at h1
    nlinarith
  exact_mod_cast h3

/-- **A meromorphic spinor of an irreducible bundle** on a surface of area `4π` does not have more
zeros than poles. -/
theorem sum_zeroOrder_nonpos (hu : IsMeromorphicSpinor ι ρ u) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hA : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi)
    (hρ : ∀ v, (∀ γ, wedge v ((ρ γ).1.mulVec v) = 0) → v = 0)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet) (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1)
    (hord : ∀ x ∈ upperHalfPlaneSet, zeroOrder u x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x) :
    ∑ x ∈ F, zeroOrder u x ≤ 0 := by
  by_contra hn
  have h0 : ∑ x ∈ F, zeroOrder u x = 1 :=
    le_antisymm (hu.sum_zeroOrder_le_one h hχ hA hU hF hord) (by omega)
  obtain ⟨hi, h1⟩ := hu.sum_zeroOrder h hχ hU hF hord
  rw [hA, ← Int.cast_sum, h0, Int.cast_one, mul_one] at h1
  obtain ⟨v, hv, h2⟩ := hu.exists_wedge_eq_zero (hu.wedge_deriv_eq_zero hχ hi (by linarith))
  exact hv (hρ v (hu.wedge_mulVec_eq_zero hv h2))

end IsMeromorphicSpinor

end FurtherTheory.Faithful
