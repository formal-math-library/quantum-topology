/-
Integrals along the orbits that converge exponentially.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.OrbitEquation

/-!
# Integrals along the orbits that converge exponentially

Let the orbits `x q t = κ q + exp (-η t) w q t` depend smoothly on `q`.  The integral of a function
that vanishes at the limits is a smooth function of the orbit, and the orbits move by a smooth flow.

## Main results

* `FurtherProofs.SeidelSmith.contDiffAt_orbitIntegral`
* `FurtherProofs.SeidelSmith.exists_orbitFlow`
-/

open Filter Metric Set MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

section Orbit

variable {P E N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {κ : P × E → E} {η : ℝ} {w : (P × E) × N → ℝ →ᵇ E}
  {x : (P × E) × N → ℝ → E}

omit [NormedSpace ℝ E] in
/-- A function that is constant along a line that converges has the value at the limit. -/
theorem eq_of_tendsto_orbit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c y : ℝ → E}
    {k : E} {F : E → V} (hF : Continuous F)
    (hc : ∀ t, 0 ≤ t → c t = y t ∧ HasDerivAt (fun t => F (c t)) 0 t)
    (hy : Tendsto y atTop (𝓝 k)) {t : ℝ} (ht : 0 ≤ t) : F (y t) = F k := by
  have h1 : ∀ t, 0 ≤ t → F (y t) = F (c 0) := fun t ht => by
    rw [← (hc t ht).1]
    exact constant_of_has_deriv_right_zero
      (fun r hr => (hc r hr.1).2.continuousAt.continuousWithinAt)
      (fun r hr => (hc r hr.1).2.hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have h2 : Tendsto (fun t => F (y t)) atTop (𝓝 (F k)) := (hF.tendsto k).comp hy
  rw [h1 t ht]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 0).mono fun t ht => (h1 t ht).symm)) h2

/-- Bounded curves with an exponential weight tend to zero. -/
theorem tendsto_exp_smul_zero (hη : 0 < η) (f : ℝ →ᵇ E) :
    Tendsto (fun t => Real.exp (-η * t) • f t) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun t => Real.exp (-η * t) * ‖f‖) (fun t => ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (Real.exp_pos _).le
  · have h1 : Tendsto (fun t : ℝ => Real.exp (-η * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hη))
    simpa using h1.mul_const ‖f‖

variable (hx : ∀ q t, x q t = κ q.1 + Real.exp (-η * t) • w q t)
include hx

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- The orbits converge. -/
theorem tendsto_orbit (hη : 0 < η) (q : (P × E) × N) : Tendsto (x q) atTop (𝓝 (κ q.1)) := by
  have h1 := (tendsto_exp_smul_zero hη (w q)).const_add (κ q.1)
  rw [add_zero] at h1
  exact h1.congr fun t => (hx q t).symm

/-- The points at one time depend smoothly on the orbit. -/
theorem contDiffAt_orbit {q : (P × E) × N} (hκ : ContDiffAt ℝ ∞ κ q.1) (hw : ContDiffAt ℝ ∞ w q)
    (t : ℝ) : ContDiffAt ℝ ∞ (fun q => x q t) q := by
  have h1 : ContDiff ℝ ∞ fun f : ℝ →ᵇ E => f t :=
    (BoundedContinuousFunction.evalCLM ℝ t (β := E)).contDiff
  simp only [hx]
  exact (hκ.comp q contDiffAt_fst).add (contDiffAt_const.smul (h1.contDiffAt.comp q hw))

/-- The derivatives of the points with respect to the orbit converge to that of the limit. -/
theorem tendsto_fderiv_orbit (hη : 0 < η) {q : (P × E) × N} (hκ : DifferentiableAt ℝ κ q.1)
    (hw : DifferentiableAt ℝ w q) (ζ : (P × E) × N) :
    Tendsto (fun t => fderiv ℝ (fun q => x q t) q ζ) atTop (𝓝 (fderiv ℝ κ q.1 ζ.1)) := by
  have h1 : ∀ t, HasFDerivAt (fun q => x q t) ((fderiv ℝ κ q.1).comp (.fst ℝ (P × E) N) +
      Real.exp (-η * t) • (BoundedContinuousFunction.evalCLM ℝ t).comp (fderiv ℝ w q)) q :=
    fun t => by
      simp only [hx]
      exact (hκ.hasFDerivAt.comp q hasFDerivAt_fst).add
        (((BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp q hw.hasFDerivAt).const_smul _)
  have h2 := (tendsto_exp_smul_zero hη (fderiv ℝ w q ζ)).const_add (fderiv ℝ κ q.1 ζ.1)
  rw [add_zero] at h2
  exact h2.congr fun t => by rw [(h1 t).fderiv]; rfl

end Orbit

/-- The integral with an exponential weight over a part of the half line is continuous on bounded
functions. -/
theorem exists_weightedIntegral {η : ℝ} (hη : 0 < η) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ∃ ℓ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, ∀ f, ℓ f = ∫ t in s, Real.exp (-η * t) • f t := by
  have hi : ∀ f : ℝ →ᵇ ℝ, IntegrableOn (fun t => Real.exp (-η * t) • f t) s := fun f =>
    (integrableOn_exp_smul hη f.continuous f.norm_coe_le_norm 0).mono_set hs
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ t in s, Real.exp (-η * t) • f t
      map_add' := fun f f' => ?_
      map_smul' := fun c f => ?_ } (∫ t in s, Real.exp (-η * t)) fun f => ?_, fun f => rfl⟩
  · rw [← integral_add (hi f) (hi f')]
    simp only [BoundedContinuousFunction.add_apply, smul_add]
  · rw [RingHom.id_apply, ← integral_smul]
    simp only [BoundedContinuousFunction.smul_apply, smul_comm c]
  · rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le
      (((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) 0).mono_set hs).mul_const _)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (Real.exp_pos _).le

variable {P E N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {κ : P × E → E} {z₀ : P × E} {η : ℝ} {w : (P × E) × N → ℝ →ᵇ E}
  {x : (P × E) × N → ℝ → E} (hx : ∀ q t, x q t = κ q.1 + Real.exp (-η * t) • w q t)
include hx

/-- A smooth function that vanishes at the limits is, along the orbits, the weight times a bounded
function that depends smoothly on the orbit. -/
theorem exists_orbitValue {Λ : P × E → ℝ} (hη : 0 < η)
    (hΛ : ∀ᶠ y in 𝓝 (z₀.1, κ z₀), ContDiffAt ℝ ∞ Λ y) (hκ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ κ z)
    (h0 : ∀ᶠ z in 𝓝 z₀, Λ (z.1, κ z) = 0) (hw₀ : w (z₀, 0) = 0)
    (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q) :
    ∃ F : (P × E) × N → ℝ →ᵇ ℝ, ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ F q ∧ ∀ t, 0 ≤ t →
      Real.exp (-η * t) • F q t = Λ (q.1.1, x q t) := by
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ E
  let Y : (P × E) × ℝ → (P × E) × ℝ := fun v => (0, Λ v.1)
  let k : P × E → (P × E) × ℝ := fun z => ((z₀.1 + z.1, κ (z₀ + z)), 0)
  have hz : Tendsto (fun z => z₀ + z) (𝓝 0) (𝓝 z₀) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero z₀)
  have hY : ∀ᶠ v in 𝓝 (k 0), ContDiffAt ℝ ∞ Y v := by
    have h1 : Tendsto (Prod.fst : (P × E) × ℝ → P × E) (𝓝 (k 0)) (𝓝 (z₀.1, κ z₀)) :=
      continuous_fst.tendsto' _ _ (by simp [k])
    filter_upwards [h1.eventually hΛ] with v hv
    exact contDiffAt_const.prodMk (hv.comp v contDiffAt_fst)
  have hk : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ k z := by
    filter_upwards [hz.eventually hκ] with z hz
    exact ((contDiffAt_const.add contDiffAt_fst).prodMk
      (ContDiffAt.comp (g := κ) z hz (contDiffAt_const.add contDiffAt_id))).prodMk contDiffAt_const
  obtain ⟨r, hr, hYr, hg⟩ := exists_isSmoothFibreFamily hη hY hk
  let J : (ℝ →ᵇ E) →L[ℝ] ℝ →ᵇ (P × E) × ℝ := ((ContinuousLinearMap.inl ℝ (P × E) ℝ).comp
    (ContinuousLinearMap.inr ℝ P E)).compLeftContinuousBounded ℝ
  let π : (ℝ →ᵇ (P × E) × ℝ) →L[ℝ] ℝ →ᵇ ℝ :=
    (ContinuousLinearMap.snd ℝ (P × E) ℝ).compLeftContinuousBounded ℝ
  let a : (P × E) × N → ℝ →ᵇ (P × E) × ((P × E) × ℝ) := fun q =>
    pairOp (P × E) ((P × E) × ℝ) (q.1 - z₀, J (w q))
  have ha : ∀ q, ContDiffAt ℝ ∞ w q → ContDiffAt ℝ ∞ a q := fun q hq =>
    (pairOp (P × E) ((P × E) × ℝ)).contDiff.contDiffAt.comp q
      ((contDiffAt_fst.sub contDiffAt_const).prodMk (J.contDiff.contDiffAt.comp q hq))
  have ha0 : a (z₀, 0) = 0 := by
    simp only [a, hw₀, sub_self, map_zero]
    exact map_zero _
  have hball : ∀ᶠ q in 𝓝 (z₀, (0 : N)), ‖a q‖ < r := by
    have h1 := (ha _ hw.self_of_nhds).continuousAt.norm
    rw [ContinuousAt, ha0, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds hr)
  refine ⟨fun q => π (FloerAnalysis.fibreMap (fun t => meanSlope Y k (weight η t)) (a q)), ?_⟩
  filter_upwards [hw, hball, (continuous_fst.tendsto (z₀, (0 : N))).eventually h0]
    with q hq hqr hq0
  refine ⟨π.contDiff.contDiffAt.comp q (((FloerAnalysis.contDiffOn_fibreMap hg).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hqr))).comp q (ha q hq)), fun t ht => ?_⟩
  have h1 : (π (FloerAnalysis.fibreMap (fun t => meanSlope Y k (weight η t)) (a q))) t =
      (meanSlope Y k (weight η t) (a q t)).2 := by
    rw [← hg.fibreMap_apply hqr]
    rfl
  have h2 := smul_meanSlope (Y := Y) (κ := k) (σ := weight η t) (z := a q t)
    fun ρ hρ => hYr _ ⟨mul_nonneg hρ.1 (weight_mem hη t).1,
      mul_le_one₀ hρ.2 (weight_mem hη t).1 (weight_mem hη t).2⟩ _
        (mem_ball_zero_iff.2 (((a q).norm_coe_le_norm t).trans_lt hqr))
  rw [h1, hx, ← weight_of_nonneg ht, ← Prod.smul_snd, h2]
  have h3 : a q t = (q.1 - z₀, ((0, w q t), 0)) := rfl
  simp [h3, Y, k, hq0]

/-- **The integral along the orbits** of a smooth function that vanishes at the limits is a smooth
function of the orbit, and its derivative is the limit of the derivatives of the integrals over
finite times. -/
theorem contDiffAt_orbitIntegral {Λ : P × E → ℝ} (hη : 0 < η)
    (hΛ : ∀ᶠ y in 𝓝 (z₀.1, κ z₀), ContDiffAt ℝ ∞ Λ y) (hκ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ κ z)
    (h0 : ∀ᶠ z in 𝓝 z₀, Λ (z.1, κ z) = 0) (hw₀ : w (z₀, 0) = 0)
    (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q) :
    ∀ᶠ q in 𝓝 (z₀, 0),
      ContDiffAt ℝ ∞ (fun q => ∫ t in Ioi (0 : ℝ), Λ (q.1.1, x q t)) q ∧
      ∀ ζ, Tendsto (fun T => fderiv ℝ (fun q => ∫ t in (0 : ℝ)..T, Λ (q.1.1, x q t)) q ζ) atTop
        (𝓝 (fderiv ℝ (fun q => ∫ t in Ioi (0 : ℝ), Λ (q.1.1, x q t)) q ζ)) := by
  obtain ⟨F, hF⟩ := exists_orbitValue hx hη hΛ hκ h0 hw₀ hw
  filter_upwards [hF.eventually_nhds] with q hq
  have hℓ : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s → ∃ ℓ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ,
      (∀ f, ℓ f = ∫ t in s, Real.exp (-η * t) • f t) ∧
        (fun q => ∫ t in s, Λ (q.1.1, x q t)) =ᶠ[𝓝 q] fun q => ℓ (F q) := fun s hs hsm => by
    obtain ⟨ℓ, hℓ⟩ := exists_weightedIntegral hη hs
    refine ⟨ℓ, hℓ, ?_⟩
    filter_upwards [hq] with q hq
    rw [hℓ]
    exact setIntegral_congr_fun hsm fun t ht => (hq.2 t (hs ht).le).symm
  have hFq := hq.self_of_nhds.1
  have hd : ∀ ℓ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, fderiv ℝ (fun q => ℓ (F q)) q = ℓ.comp (fderiv ℝ F q) :=
    fun ℓ => (ℓ.hasFDerivAt.comp q (hFq.differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := hℓ (Ioi 0) subset_rfl measurableSet_Ioi
  refine ⟨(ℓ.contDiff.contDiffAt.comp q hFq).congr_of_eventuallyEq hℓ₂, fun ζ => ?_⟩
  rw [hℓ₂.fderiv_eq, hd, ContinuousLinearMap.comp_apply, hℓ₁]
  refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_smul hη
    (fderiv ℝ F q ζ).continuous (fderiv ℝ F q ζ).norm_coe_le_norm 0) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  obtain ⟨ℓ', hℓ'₁, hℓ'₂⟩ := hℓ (Ioc 0 T) Ioc_subset_Ioi_self measurableSet_Ioc
  simp only [intervalIntegral.integral_of_le hT, id]
  rw [hℓ'₂.fderiv_eq, hd, ContinuousLinearMap.comp_apply, hℓ'₁]

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [NormedSpace ℝ N] in
/-- Near an orbit that rests the orbits stay near its point. -/
theorem eventually_orbit_mem (hη : 0 < η) (hκ : ContinuousAt κ z₀) (hw₀ : w (z₀, 0) = 0)
    (hw : ContinuousAt w (z₀, 0)) {U : Set (P × E)} (hU : U ∈ 𝓝 (z₀.1, κ z₀)) :
    ∀ᶠ q in 𝓝 (z₀, (0 : N)), ∀ t, 0 ≤ t → (q.1.1, x q t) ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : ContinuousAt (fun q : (P × E) × N => ‖q.1.1 - z₀.1‖) (z₀, 0) := by fun_prop
  have h2 : ContinuousAt (fun q => ‖κ q.1 - κ z₀‖ + ‖w q‖) (z₀, 0) :=
    ((hκ.comp_of_eq (f := Prod.fst) (x := (z₀, (0 : N))) continuousAt_fst rfl).sub
      continuousAt_const).norm.add hw.norm
  filter_upwards [h1.eventually (gt_mem_nhds (a := δ) (by simpa using hδ)),
    h2.eventually (gt_mem_nhds (a := δ) (by simpa [hw₀] using hδ))] with q hq₁ hq₂ t ht
  refine hδU (mem_ball_iff_norm.2 (max_lt hq₁ (lt_of_le_of_lt ?_ hq₂)))
  rw [Prod.snd_sub, hx, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη.le) ht))).trans ((w q).norm_coe_le_norm t)

/-- **The flow of the orbits.**  The orbits are parts of the lines of a smooth flow. -/
theorem exists_orbitFlow {Y : P × E → E} (hη : 0 < η)
    (hY : ∀ᶠ y in 𝓝 (z₀.1, κ z₀), ContDiffAt ℝ ∞ Y y) (hκ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ κ z)
    (hw₀ : w (z₀, 0) = 0) (hw : ∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q ∧ ∀ t, 0 < t →
      HasDerivAt (x q) (Y (q.1.1, x q t)) t) :
    ∃ Θ : ℝ × (P × E) → E, ContDiff ℝ ∞ Θ ∧ ∀ᶠ q in 𝓝 (z₀, 0), ∀ t, 0 ≤ t →
      Θ (t, (q.1.1, x q 0)) = x q t ∧
        HasDerivAt (fun t => Θ (t, (q.1.1, x q 0))) (Y (q.1.1, x q t)) t := by
  obtain ⟨U, hUY, hU, hy₀⟩ := _root_.eventually_nhds_iff.1 hY
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := _root_.SeidelSmith.exists_cutoff hU isCompact_singleton
    (singleton_subset_iff.2 hy₀)
  rw [nhdsSet_singleton] at hχ1
  let V : P × E → P × E := fun y => χ y • (0, Y y)
  have hV : ContDiff ℝ ∞ V := _root_.SeidelSmith.contDiff_smul_of_tsupport_subset hU hχ hχU
    fun y hy => (contDiffAt_const.prodMk (hUY y hy)).contDiffWithinAt
  have hVc : HasCompactSupport V := hχc.smul_right
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hV hVc
  have hnear := eventually_orbit_mem hx hη hκ.self_of_nhds.continuousAt hw₀
    hw.self_of_nhds.1.continuousAt hχ1
  refine ⟨fun a => (Θ a.1 a.2).2, contDiff_snd.comp hΘ, ?_⟩
  filter_upwards [hw, hnear] with q hq hqχ t ht
  let c : ℝ → P × E := fun t => (q.1.1, x q t)
  have hcV : ∀ t, 0 ≤ t → V (c t) = (0, Y (c t)) := fun t ht => by
    simp only [V, c, hqχ t ht, one_smul]
  have hc : Continuous c := by
    simp only [c, hx]
    fun_prop
  have key : Θ t (c 0) = c t := by
    have h1 := ODE_solution_unique_of_mem_Icc (a := 0) (b := t + 2) (t₀ := 1) (v := fun _ => V)
      (s := fun _ => univ) (f := fun r => Θ (r - 1) (c 1)) (g := c) (K := C)
      (fun _ _ => hC.lipschitzOnWith) ⟨one_pos, by linarith⟩
      (fun r _ => ((hd (r - 1) (c 1)).comp_sub_const r 1).continuousAt.continuousWithinAt)
      (fun r _ => (hd (r - 1) (c 1)).comp_sub_const r 1) (fun _ _ => mem_univ _) hc.continuousOn
      (fun r hr => by
        rw [hcV r hr.1.le]
        exact (hasDerivAt_const r q.1.1).prodMk (hq.2 r hr.1)) (fun _ _ => mem_univ _)
      (by simp only [sub_self, h0])
    have h2 := h1 (x := 0) ⟨le_rfl, by linarith⟩
    have h3 := h1 (x := t) ⟨ht, by linarith⟩
    simp only at h2 h3
    rw [← h2, ← h3, ← hadd]
    congr 1
    ring
  refine ⟨congrArg Prod.snd key, ?_⟩
  have h1 := (hd t (c 0)).hasFDerivAt.snd.hasDerivAt
  rw [key, hcV t ht] at h1
  exact h1.congr_deriv (one_smul ℝ _)

end FurtherProofs.SeidelSmith

end
