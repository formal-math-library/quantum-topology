/-
The lines of the points of a curve near a cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ActionRate

/-!
# Exponential decay of the lines

On necks near the cylinder over a nondegenerate chord the lines through the points of a curve come
exponentially near to the line of the chord: by the mean value theorem there are slices with little
energy nearby, and the contact part of the velocity of a slice bounds the distance of the lines from
that of the chord.

## Main result

* `KnotContact.Compactness.IsNeckSetting.hasRate_orientedLine`: the decay of the lines.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {i : Chord L × Bool}

theorem orientedLine_reebFlow {x : Phase} (hx : ‖x.2‖ = 1) (a : ℝ) :
    orientedLine (reebFlow a x) = orientedLine x := by
  have h1 : ⟪x.2, x.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  refine Prod.ext ?_ rfl
  simp only [orientedLine, reebFlow, hx, inv_one, one_smul, inner_add_left, real_inner_smul_left,
    h1]
  module

/-- **A slice near a nondegenerate chord** stays near the line of the chord, by the contact part of
its velocity. -/
theorem exists_norm_orientedLine_sub_le (hL : IsLagrangianCone L) (hi : i.1.IsNondegenerate)
    (M : ℝ) : ∃ C ε : ℝ, 0 < ε ∧ ∀ (γ v : ℝ → Phase) (s : ℝ), 0 < s →
      ContinuousOn γ (Icc 0 Real.pi) → ContinuousOn v (Icc 0 Real.pi) →
      (∀ t ∈ Ioo 0 Real.pi, HasDerivAt γ (v t) t) → MapsTo γ (Icc 0 Real.pi) punctured →
      γ 0 ∈ L → γ Real.pi ∈ L → (∀ t ∈ Icc 0 Real.pi, ‖(γ t).1‖ ≤ M) →
      (∀ t ∈ Icc 0 Real.pi, relDist (γ t) (scaleFibre s (stripCylinder i (t * Complex.I))) ≤ ε) →
        ∀ t ∈ Icc 0 Real.pi, ‖orientedLine (γ t) - orientedLine (cylinderStart i)‖ ≤
          C * ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (v t)‖ := by
  obtain ⟨C, ε, hε, H⟩ := hi
  have hπ := Real.pi_pos
  refine ⟨(1 + |C|) * (1 + 2 * M), ε, hε, fun γ v s hs hγ hv hd h0 hγ0 hγπ hM hnear t ht => ?_⟩
  set I := ∫ t in (0 : ℝ)..Real.pi, ‖contactPart (γ t) (v t)‖
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
  -- the motion between two points
  have hmove {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
      ‖orientedLine (γ b) - orientedLine (γ a)‖ ≤ (1 + 2 * M) * I := by
    have hsub : Icc a b ⊆ Icc 0 Real.pi := Icc_subset_Icc ha hb
    refine (norm_orientedLine_sub_le hab (hγ.mono hsub) (hv.mono hsub)
      (fun t ht => hd t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩) (h0.mono_left hsub)
      fun t ht => hM t (hsub ht)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ fun t => norm_nonneg _)
      ((continuousOn_contactPart hγ hv h0).norm.intervalIntegrable_of_Icc hπ.le)
  have hline : orientedLine (cylinderStart i) = orientedLine i.1.start :=
    orientedLine_reebFlow i.1.norm_start _
  have h0' : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.2 hπ.le
  have hπ' : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.2 hπ.le
  -- one end is near the line
  have hend {y z : ℝ} (hy : y ∈ Icc 0 Real.pi) (hz : z ∈ Icc 0 Real.pi) (hyL : γ y ∈ L)
      (hzL : γ z ∈ L) (hy' : stripCylinder i (y * Complex.I) = i.1.start)
      (hz' : stripCylinder i (z * Complex.I) = reebFlow i.1.length i.1.start) :
      ‖orientedLine (γ y) - orientedLine i.1.start‖ ≤
        |C| * ‖orientedLine (γ y) - orientedLine (γ z)‖ := by
    have h1 := hnear y hy
    have h2 := hnear z hz
    rw [hy', ← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne'] at h1
    rw [hz', ← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne'] at h2
    have h3 := H _ (hL.scale_mem _ hyL _ (inv_pos.2 hs)) _ (hL.scale_mem _ hzL _ (inv_pos.2 hs))
      h1 h2
    rw [orientedLine_scaleFibre (inv_pos.2 hs), orientedLine_scaleFibre (inv_pos.2 hs)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  obtain ⟨b, hb, hbI⟩ : ∃ b, (b = 0 ∨ b = Real.pi) ∧
      ‖orientedLine (γ b) - orientedLine i.1.start‖ ≤ |C| * ((1 + 2 * M) * I) := by
    have h1 := hmove le_rfl hπ.le le_rfl
    obtain ⟨c, _ | _⟩ := i
    · refine ⟨0, .inl rfl, (hend h0' hπ' hγ0 hγπ ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_
        (abs_nonneg C))⟩
      · simp [stripCylinder, flowCylinder]
      · simp [stripCylinder, flowCylinder, reebFlow, Real.pi_ne_zero]
      · rwa [norm_sub_rev]
    · refine ⟨Real.pi, .inr rfl, (hend hπ' h0' hγπ hγ0 ?_ ?_).trans (mul_le_mul_of_nonneg_left h1
        (abs_nonneg C))⟩
      · simp [stripCylinder, flowCylinder]
      · simp [stripCylinder, flowCylinder, reebFlow, Real.pi_ne_zero]
  rw [hline]
  have h1 : ‖orientedLine (γ t) - orientedLine (γ b)‖ ≤ (1 + 2 * M) * I := by
    rcases hb with rfl | rfl
    · exact hmove le_rfl ht.1 ht.2
    · rw [norm_sub_rev]
      exact hmove ht.1 ht.2 le_rfl
  have h2 := norm_sub_le_norm_sub_add_norm_sub (orientedLine (γ t)) (orientedLine (γ b))
    (orientedLine i.1.start)
  linarith

variable {r : ℝ} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x t t' : ℕ → ℝ} {θ : ℝ}

private theorem IsNeckSetting.hasRate_orientedLine_zero (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') (hθ : 1 / 2 < θ) :
    HasRate t t' θ (fun n w => orientedLine (u n (x n + Complex.exp w)) -
      orientedLine (cylinderStart i)) 0 (r / 3) := by
  have h := hN.isFamily
  have hL := hN.isLagrangianCone
  have hr := hN.pos
  obtain ⟨c, hc0, hcp⟩ := hN.exists_isContactBound
  obtain ⟨C, ε, hε, hslice⟩ := exists_norm_orientedLine_sub_le hL hN.isNondegenerate R
  have hπ := Real.pi_pos
  set δ := (θ - 1 / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hθ' : 1 / 2 < θ - δ := by rw [hδ]; linarith
  obtain ⟨M, hM⟩ := hN.exists_abs_halfAction_sub_le T u x t t' hu (θ - δ) hθ'
  obtain ⟨B, hB⟩ := hu.hasRate_comp h hL hθ' (Φ := orientedLine)
    (fun y hy => (contDiffAt_orientedLine hy).contDiffWithinAt)
    (fun c hc y => orientedLine_scaleFibre hc y) 1
  set M₂ := 2 * |M| * Real.exp (r * δ) / (δ * c)
  refine ⟨|C| * (Real.pi + M₂) + |B| * δ, ?_⟩
  filter_upwards [hM, hB, hu.eventually_slice_near hθ' hε] with n hM hB hnear w hw hd
  set U : ℂ → Phase := fun w => u n (x n + Complex.exp w) with hUdef
  have hU : IsBoundedCurve (T n) L R endStrip {w | 0 < neckDepth (t n) (t' n) w} U :=
    hu.isBoundedCurve_strip h n
  set d := neckDepth (t n) (t' n) w with hd'
  set σ := Real.exp (-(r / 3) * d)
  have hσ : 0 < σ := Real.exp_pos _
  have hσ1 : σ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hdepth {z : ℂ} (hz : ‖z - w‖ ≤ δ * σ) : d - δ ≤ neckDepth (t n) (t' n) z :=
    (sub_le_sub_left (hz.trans (mul_le_of_le_one_right hδ0.le hσ1)) d).trans
      (neckDepth_sub_le _ _ _ _)
  have hdist {τ : ℝ} (hτ : τ ∈ Icc w.re (w.re + δ * σ)) :
      ‖(τ + w.im * Complex.I : ℂ) - w‖ ≤ δ * σ := by
    have h2 : (τ + w.im * Complex.I : ℂ) - w = ((τ - w.re : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hτ.1)]
    linarith [hτ.2]
  have hre {τ : ℝ} (hτ : τ ∈ Icc w.re (w.re + δ * σ)) : θ - δ ≤ neckDepth (t n) (t' n) τ ∧
      d - δ ≤ neckDepth (t n) (t' n) τ := by
    have h1 := hdepth (hdist hτ)
    have h2 : neckDepth (t n) (t' n) (τ + w.im * Complex.I) = neckDepth (t n) (t' n) τ := by
      simp [neckDepth]
    rw [h2] at h1
    exact ⟨(sub_le_sub_right hd δ).trans h1, h1⟩
  have hmem {τ : ℝ} (hτ : τ ∈ Icc w.re (w.re + δ * σ)) : t n < τ ∧ τ < t' n :=
    neckDepth_pos_iff.1 ((by linarith : 0 < θ - δ).trans_le (hre hτ).1)
  -- a slice with little energy
  obtain ⟨τ, hτ, hτE⟩ : ∃ τ ∈ Icc w.re (w.re + δ * σ), ∫ φ in (0 : ℝ)..Real.pi,
      ‖contactPart (U (τ + φ * Complex.I)) (fderivWithin ℝ U endStrip (τ + φ * Complex.I)
        Complex.I)‖ ^ 2 ≤ M₂ * σ ^ 2 := by
    have hlt : w.re < w.re + δ * σ := lt_add_of_pos_right _ (mul_pos hδ0 hσ)
    have hderiv {τ : ℝ} (hτ : τ ∈ Icc w.re (w.re + δ * σ)) :=
      h.hasDerivAt_halfAction hL (hu.mem n) (hu.isBoundedCurve n) (hmem hτ)
    obtain ⟨τ, hτ, hτ'⟩ := exists_hasDerivAt_eq_slope _ _ hlt
      (fun τ hτ => (hderiv hτ).continuousAt.continuousWithinAt)
      fun τ hτ => hderiv (Ioo_subset_Icc_self hτ)
    refine ⟨τ, Ioo_subset_Icc_self hτ, ?_⟩
    obtain ⟨J, hJ, hTJ, hJc⟩ := hcp (T n) (hu.mem n)
    have h1 := (hu.isBoundedCurve n).integral_contactPart_le (hmem (Ioo_subset_Icc_self hτ)).1
      (hmem (Ioo_subset_Icc_self hτ)).2 hJ hTJ hJc
    rw [hτ', add_sub_cancel_left] at h1
    have h2 {τ : ℝ} (hτ : τ ∈ Icc w.re (w.re + δ * σ)) :
        |(T n).halfAction (u n) (x n) (Real.exp τ) - (chordCylinders L).action i| ≤
          |M| * Real.exp (r * δ) * σ ^ 3 := by
      refine (hM τ (hre hτ).1).trans ?_
      rw [mul_assoc]
      refine mul_le_mul (le_abs_self M) ?_ (Real.exp_pos _).le (abs_nonneg M)
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hre hτ).2 hr.le
      push_cast
      linarith
    have h3 := h2 (left_mem_Icc.2 hlt.le)
    have h4 := h2 (right_mem_Icc.2 hlt.le)
    set E := ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (U (τ + φ * Complex.I))
      (fderivWithin ℝ U endStrip (τ + φ * Complex.I) Complex.I)‖ ^ 2
    rw [le_div_iff₀ (mul_pos hδ0 hσ)] at h1
    have h5 : E * (δ * c) * σ ≤ 2 * |M| * Real.exp (r * δ) * σ ^ 2 * σ := by
      linarith [(abs_le.1 h3).1, (abs_le.1 h4).2]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hδ0 hc0)]
    exact le_of_mul_le_mul_right h5 hσ
  -- the lines of its points are near that of the chord
  obtain ⟨s, hs, hnear⟩ := hnear τ (hre hτ).1
  have hv := hU.continuousOn_velocity (hmem hτ).1 (hmem hτ).2
  have hγ := (hU.contDiffOn_slice (hmem hτ).1 (hmem hτ).2).continuousOn
  have hγ0 {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) := slice_mem (hmem hτ).1 (hmem hτ).2 hφ
  have hcont := (continuousOn_contactPart hγ hv fun φ hφ => hU.mapsTo (hγ0 hφ)).norm
  have hI : ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (U (τ + φ * Complex.I))
      (fderivWithin ℝ U endStrip (τ + φ * Complex.I) Complex.I)‖ ≤ (Real.pi + M₂) * σ := by
    set f : ℝ → ℝ := fun φ => ‖contactPart (U (τ + φ * Complex.I))
      (fderivWithin ℝ U endStrip (τ + φ * Complex.I) Complex.I)‖
    have hint : IntervalIntegrable (fun φ => σ⁻¹ * f φ ^ 2) volume 0 Real.pi :=
      ((hcont.pow 2).const_mul σ⁻¹).intervalIntegrable_of_Icc hπ.le
    refine (intervalIntegral.integral_mono_on (μ := volume) hπ.le
      (hcont.intervalIntegrable_of_Icc hπ.le) (intervalIntegrable_const.add hint)
      (g := fun φ => σ + σ⁻¹ * f φ ^ 2) fun φ _ => ?_).trans ?_
    · rw [← sub_nonneg]
      have h1 : σ + σ⁻¹ * f φ ^ 2 - f φ = σ⁻¹ * ((σ - f φ / 2) ^ 2 + 3 / 4 * f φ ^ 2) := by
        field_simp
        ring
      rw [h1]
      positivity
    · rw [intervalIntegral.integral_add intervalIntegrable_const hint,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
        add_mul]
      refine add_le_add_right ((mul_le_mul_of_nonneg_left hτE (inv_pos.2 hσ).le).trans_eq ?_) _
      field_simp
  have hline := hslice _ _ s hs hγ hv (fun φ hφ => hU.hasDerivAt_slice (hmem hτ).1 (hmem hτ).2 hφ)
    (fun φ hφ => hU.mapsTo (hγ0 hφ)) (hU.slice_mem_cone (hmem hτ).1 (hmem hτ).2).1
    (hU.slice_mem_cone (hmem hτ).1 (hmem hτ).2).2 (fun φ hφ => hU.norm_le _ (hγ0 hφ)) hnear
    w.im hw
  -- from there to the point
  set V : ℂ → Phase := fun w => orientedLine (U w)
  have hV : ∀ z ∈ endStrip ∩ closedBall w (δ * σ),
      DifferentiableWithinAt ℝ V endStrip z ∧ ‖fderivWithin ℝ V endStrip z‖ ≤ |B| := fun z hz => by
    have h1 := hdepth (mem_closedBall_iff_norm.1 hz.2)
    have h2 : θ - δ ≤ neckDepth (t n) (t' n) z := (sub_le_sub_right hd δ).trans h1
    have h3 := hB z hz.1 h2
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one,
      norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip z hz.1)] at h3
    refine ⟨?_, h3.trans (le_abs_self B)⟩
    have h4 : z ∈ {w | 0 < neckDepth (t n) (t' n) w} := (by linarith : 0 < θ - δ).trans_le h2
    have h5 := hU.contDiffOn.differentiableOn (by simp) z ⟨h4, hz.1⟩
    rw [inter_comm, differentiableWithinAt_inter (hU.isOpen.mem_nhds h4)] at h5
    exact ((contDiffAt_orientedLine (hU.mapsTo ⟨h4, hz.1⟩)).differentiableAt
      (by simp)).comp_differentiableWithinAt z h5
  have hconv : Convex ℝ (endStrip ∩ closedBall w (δ * σ)) := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    exact (convex_Icc (0 : ℝ) Real.pi).linear_preimage Complex.imLm
  have hmove := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hV z hz).1.hasFDerivWithinAt.mono inter_subset_left) (fun z hz => (hV z hz).2)
    ⟨by simpa [endStrip] using hw, mem_closedBall_iff_norm.2 (hdist hτ)⟩
    ⟨hw, mem_closedBall_self (by positivity)⟩
  rw [norm_iteratedFDerivWithin_zero, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (τ + w.im * Complex.I)) _).trans
    ((add_comm _ _).trans_le (add_le_add (hline.trans ?_) (hmove.trans ?_)))
  · rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) hI (intervalIntegral.integral_nonneg hπ.le fun φ _ =>
      norm_nonneg _) (abs_nonneg C)
  · rw [mul_assoc, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hdist hτ) (abs_nonneg B)

/-- **The lines of the points** come exponentially near to the line of the chord, with all
derivatives. -/
theorem IsNeckSetting.hasRate_orientedLine (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') (hθ : 1 / 2 < θ) (hθ' : θ < 1) (k : ℕ) :
    HasRate t t' θ (fun n w => orientedLine (u n (x n + Complex.exp w)) -
      orientedLine (cylinderStart i)) k (r / 6) := by
  have hΦ : ContDiffOn ℝ ∞ (fun x => orientedLine x - orientedLine (cylinderStart i)) punctured :=
    fun x hx => ((contDiffAt_orientedLine hx).sub contDiffAt_const).contDiffWithinAt
  have key := HasRate.half (by linarith) hθ' hu.length
    (.of_forall fun n => hu.contDiffOn_comp hN.isFamily hΦ n)
    (fun k => hu.hasRate_comp hN.isFamily hN.isLagrangianCone hθ hΦ
      (fun c hc _ => by rw [orientedLine_scaleFibre hc]) k) (by linarith [hN.pos])
    (hN.hasRate_orientedLine_zero hu hθ) k
  rwa [div_div, show (3 * 2 : ℝ) = 6 by norm_num] at key

end KnotContact.Compactness
