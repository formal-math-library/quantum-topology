/-
Changing an angle on a collar of a solid torus into the angle of the disc coordinate near the
core, without critical points.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Blending an angle into the meridian angle

On the collar `1 < ‖w‖ ≤ c` of the solid torus with coordinates `(t, w)` let the angle
`arg w + k t + U` have non-zero differential along every torus `‖w‖ = r`.  Then there is a smooth
complex function on `ℝ × ℂ`, `2π`-periodic in `t`, that vanishes exactly on the core, is
`e ^ (i k t) w` to first order there, has the given angle near `‖w‖ = c` and whose angle has no
critical point: between the radii `a < b` the angle is `arg w + k t + τ (U - 2 π m)` for a cut-off
`τ`; where `τ` is near `0` or `1` the differential along the tori does not vanish, and in between
the radial derivative does not, for a large integer `m`.

## Main results

* `Knot.exists_angleBlend`: the function.
-/

open scoped ContDiff ComplexConjugate
open Set

noncomputable section

namespace Knot

/-- Two points that differ by a whole period in the first variable. -/
theorem exists_periodic_representative {F : ℝ × ℂ → ℂ}
    (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) (t : ℝ) (w : ℂ) :
    ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), F (t, w) = F (s, w) ∧
      ∀ v, fderiv ℝ F (t, w) v = fderiv ℝ F (s, w) v := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zero_add] at hm
  have hper : ∀ u, F (u + (m • (2 * Real.pi), (0 : ℂ))) = F u := fun u => by
    have h : Function.Periodic (fun s => F (s, u.2)) (2 * Real.pi) := fun s => hF s u.2
    rw [show u + (m • (2 * Real.pi), (0 : ℂ)) = (u.1 + m • (2 * Real.pi), u.2) from
      Prod.ext rfl (by simp)]
    exact h.zsmul m u.1
  refine ⟨t + m • (2 * Real.pi), ⟨hm.1, hm.2.le⟩, ?_, fun v => ?_⟩
  · simpa using (hper (t, w)).symm
  · have h := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (t, w))
      (m • (2 * Real.pi), (0 : ℂ))
    rw [show (fun u => F (u + (m • (2 * Real.pi), (0 : ℂ)))) = F from funext hper] at h
    rw [h]
    simp

/-- A positive rescaling of the disc coordinate that is the identity near the core and has
modulus one outside the unit disc. -/
theorem exists_discScale : ∃ s : ℂ → ℝ, ContDiff ℝ ∞ s ∧ (∀ w, 0 < s w) ∧
    (∀ᶠ w in nhds 0, s w = 1) ∧ ∀ w, 1 ≤ ‖w‖ → s w = ‖w‖⁻¹ := by
  set ψ : ℂ → ℝ := fun w => Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  refine ⟨fun w => 1 - ψ w + ψ w * ‖w‖⁻¹, contDiff_iff_contDiffAt.2 fun w => ?_, fun w => ?_, ?_,
    fun w hw => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
      rw [mem_ball_zero_iff] at hu
      have : ψ u = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg u])
      rw [this]
      simp
    · exact (contDiffAt_const.sub hψs.contDiffAt).add
        (hψs.contDiffAt.mul ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)))
  · rcases eq_or_ne w 0 with rfl | hw
    · have : ψ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp [this]
    · have h0 : 0 ≤ ψ w := Real.smoothTransition.nonneg _
      have h1 : ψ w ≤ 1 := Real.smoothTransition.le_one _
      have hi : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [mul_pos h hi]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    rw [mem_ball_zero_iff] at hu
    have : ψ u = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg u])
    simp [this]
  · have : ψ w = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    simp [this]

/-- The differential of the angle of `e ^ (i E) s(w) w`. -/
theorem im_conj_mul_fderiv_exp_mul {E : ℝ × ℂ → ℝ} {s : ℂ → ℝ} {p : ℝ × ℂ}
    (hE : DifferentiableAt ℝ E p) (hs : DifferentiableAt ℝ s p.2) (v : ℝ × ℂ) :
    (conj (Complex.exp (E p * Complex.I) * (s p.2 * p.2)) *
        fderiv ℝ (fun q : ℝ × ℂ => Complex.exp (E q * Complex.I) * (s q.2 * q.2)) p v).im =
      s p.2 ^ 2 * (‖p.2‖ ^ 2 * fderiv ℝ E p v + (conj p.2 * v.2).im) := by
  have h1 : HasFDerivAt (fun q => Complex.exp (E q * Complex.I))
      (Complex.exp (E p * Complex.I) •
        ((Complex.I : ℂ) • Complex.ofRealCLM.comp (fderiv ℝ E p))) p := by
    exact (((Complex.ofRealCLM.hasFDerivAt.comp p hE.hasFDerivAt).mul_const Complex.I).cexp)
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => ((s q.2 : ℝ) : ℂ) * q.2)
      (((s p.2 : ℝ) : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ +
        p.2 • Complex.ofRealCLM.comp ((fderiv ℝ s p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p (hs.hasFDerivAt.comp p hasFDerivAt_snd)).mul
      hasFDerivAt_snd
  have he : conj (Complex.exp (E p * Complex.I)) * Complex.exp (E p * Complex.I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  have hw : conj p.2 * p.2 = ((‖p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    simp
  rw [(h1.fun_mul h2).fderiv]
  have key : conj (Complex.exp (E p * Complex.I) * ((s p.2 : ℂ) * p.2)) *
      (Complex.exp (E p * Complex.I) * ((s p.2 : ℂ) * v.2 + p.2 * (fderiv ℝ s p.2 v.2 : ℂ)) +
        (s p.2 : ℂ) * p.2 *
          (Complex.exp (E p * Complex.I) * (Complex.I * (fderiv ℝ E p v : ℂ)))) =
      (s p.2 : ℂ) * ((s p.2 : ℂ) * (conj p.2 * v.2) +
        ((‖p.2‖ ^ 2 : ℝ) : ℂ) * (fderiv ℝ s p.2 v.2 : ℂ) +
          Complex.I * ((s p.2 : ℂ) * ((‖p.2‖ ^ 2 : ℝ) : ℂ) * (fderiv ℝ E p v : ℂ))) := by
    rw [map_mul, map_mul, Complex.conj_ofReal]
    linear_combination ((s p.2 : ℂ) * conj p.2 * ((s p.2 : ℂ) * v.2 +
      p.2 * (fderiv ℝ s p.2 v.2 : ℂ) +
        (s p.2 : ℂ) * p.2 * (Complex.I * (fderiv ℝ E p v : ℂ)))) * he +
      ((s p.2 : ℂ) * ((fderiv ℝ s p.2 v.2 : ℂ) +
        Complex.I * (s p.2 : ℂ) * (fderiv ℝ E p v : ℂ))) * hw
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, Complex.ofRealCLM_apply]
  rw [key]
  simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Blending an angle into the meridian angle.**  If on the collar `1 < ‖w‖ ≤ c` the angle
`arg w + k t + U` has non-zero differential along the tori, some smooth periodic function of
`ℝ × ℂ` vanishes exactly on the core, to first order as `e ^ (i k t) w`, has that angle from a
radius `b < c` on and its angle has no critical point inside the radius `c`. -/
theorem exists_angleBlend {U : ℝ × ℂ → ℝ} {k : ℤ} {c : ℝ} (hc : 1 < c)
    (hUs : ContDiffOn ℝ ∞ U {p | 1 < ‖p.2‖})
    (hUper : ∀ t w, 1 < ‖w‖ → U (t + 2 * Real.pi, w) = U (t, w))
    (htan : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → ‖p.2‖ ≤ c →
      (k : ℝ) + fderiv ℝ U p (1, 0) ≠ 0 ∨ 1 + fderiv ℝ U p (0, Complex.I * p.2) ≠ 0) :
    ∃ (b : ℝ) (F : ℝ × ℂ → ℂ), 1 < b ∧ b < c ∧ ContDiff ℝ ∞ F ∧
      (∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) ∧ (∀ p, F p = 0 ↔ p.2 = 0) ∧
      (∀ t v, fderiv ℝ F (t, 0) v = Complex.exp ((k * t : ℝ) * Complex.I) * v.2) ∧
      (∀ p : ℝ × ℂ, b ≤ ‖p.2‖ →
        F p = Complex.exp ((k * p.1 + U p : ℝ) * Complex.I) * (‖p.2‖⁻¹ • p.2)) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ c → ∃ v, (conj (F p) * fderiv ℝ F p v).im ≠ 0 := by
  classical
  obtain ⟨a, ha1, hac⟩ := exists_between hc
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  have hab2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set V : Set (ℝ × ℂ) := {p | 1 < ‖p.2‖} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_snd.norm
  -- the cut-off
  set τ : ℂ → ℝ := fun w => Real.smoothTransition ((‖w‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hτ0 : ∀ w : ℂ, ‖w‖ ≤ a → τ w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) hab2.le)
  have hτ1 : ∀ w : ℂ, b ≤ ‖w‖ → τ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hab2]; nlinarith)
  have hτd : ∀ w u : ℂ, fderiv ℝ τ w u =
      deriv Real.smoothTransition ((‖w‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) *
        (2 * inner ℝ w u / (b ^ 2 - a ^ 2)) := fun w u => by
    have h : HasFDerivAt τ _ w :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
        |>.comp_hasFDerivAt w
          (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const (a ^ 2)).mul_const
            ((b ^ 2 - a ^ 2)⁻¹))
    rw [h.fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv, nsmul_eq_mul]
    push_cast
    ring
  -- the large integer
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ (Metric.closedBall 0 b \ Metric.ball 0 a)
    with hK
  have hKc : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have hKn : ∀ p ∈ K, a ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ b := fun p hp =>
    ⟨le_of_not_gt fun h => hp.2.2 (mem_ball_zero_iff.2 h), mem_closedBall_zero_iff.1 hp.2.1⟩
  have hKV : K ⊆ V := fun p hp => ha1.trans_le (hKn p hp).1
  set T1 : ℝ × ℂ → ℝ := fun p => (k : ℝ) + τ p.2 * fderiv ℝ U p (1, 0) with hT1
  set T2 : ℝ × ℂ → ℝ := fun p => 1 + τ p.2 * fderiv ℝ U p (0, Complex.I * p.2) with hT2
  set d : ℝ × ℂ → ℝ := fun p => deriv Real.smoothTransition
    ((‖p.2‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) with hd
  have hdU : ContinuousOn (fderiv ℝ U) V := hUs.continuousOn_fderiv_of_isOpen hVo (by simp)
  have hτc : ContinuousOn (fun p : ℝ × ℂ => τ p.2) V :=
    (hτs.continuous.comp continuous_snd).continuousOn
  have hT1c : ContinuousOn T1 V :=
    continuousOn_const.add (hτc.mul (hdU.clm_apply continuousOn_const))
  have hT2c : ContinuousOn T2 V :=
    continuousOn_const.add (hτc.mul (hdU.clm_apply (by fun_prop)))
  have hdc : Continuous d :=
    ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).comp (by fun_prop)
  set Z : Set (ℝ × ℂ) := K ∩ {p | T1 p = 0 ∧ T2 p = 0} with hZ
  have hZc : IsCompact Z := by
    refine hKc.of_isClosed_subset ?_ inter_subset_left
    have h1 := (hT1c.mono hKV).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
      (t := {(0 : ℝ)})
    have h2 := (hT2c.mono hKV).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
      (t := {(0 : ℝ)})
    convert h1.inter h2 using 1
    ext p
    simp only [hZ, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    tauto
  have hZd : ∀ p ∈ Z, 0 < d p := fun p hp => by
    obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨h1, h2⟩ := hKn p hp1
    have ha : a < ‖p.2‖ := lt_of_le_of_ne h1 fun h => by
      simp only [hT2, hτ0 p.2 h.ge, zero_mul, add_zero] at hp3
      exact one_ne_zero hp3
    have hb : ‖p.2‖ < b := lt_of_le_of_ne h2 fun h => by
      simp only [hT1, hτ1 p.2 h.ge, one_mul] at hp2
      simp only [hT2, hτ1 p.2 h.ge, one_mul] at hp3
      exact (htan p (hKV hp1) (h ▸ hbc.le)).elim (fun h' => h' hp2) fun h' => h' hp3
    obtain ⟨e, he, hde⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
      (x := (‖p.2‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) (div_pos (by nlinarith) hab2)
      ((div_lt_one hab2).2 (by nlinarith [norm_nonneg p.2]))
    simp only [hd, hde.deriv]
    exact he
  set h : ℝ × ℂ → ℝ := fun p =>
    U p + τ p.2 * fderiv ℝ U p (0, p.2) * (b ^ 2 - a ^ 2) / (2 * ‖p.2‖ ^ 2 * d p) with hh
  have hhc : ContinuousOn h Z := by
    have hZV : Z ⊆ V := inter_subset_left.trans hKV
    refine (hUs.continuousOn.mono hZV).add (ContinuousOn.div ?_ (by fun_prop) fun p hp => ?_)
    · exact (((hτc.mul (hdU.clm_apply (by fun_prop))).mono hZV).mul continuousOn_const)
    · exact mul_ne_zero (mul_ne_zero two_ne_zero
        (pow_ne_zero 2 (zero_lt_one.trans (hZV hp)).ne')) (hZd p hp).ne'
  obtain ⟨M, hM⟩ := hZc.bddAbove_image hhc
  obtain ⟨m, hm⟩ := exists_nat_gt (M / (2 * Real.pi))
  rw [div_lt_iff₀ Real.two_pi_pos] at hm
  -- the function
  obtain ⟨s, hs, hspos, hs1, hsout⟩ := exists_discScale
  set B : ℝ × ℂ → ℝ := fun p =>
    if 1 < ‖p.2‖ then τ p.2 * (U p - m * (2 * Real.pi)) else 0 with hB
  have hBV : ∀ p ∈ V, B p = τ p.2 * (U p - m * (2 * Real.pi)) := fun p hp => if_pos hp
  have hB0 : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ a → B p = 0 := fun p hp => by
    simp only [hB]
    split_ifs
    · rw [hτ0 p.2 hp, zero_mul]
    · rfl
  have hBd : ∀ p ∈ V, HasFDerivAt B (τ p.2 • fderiv ℝ U p + (U p - m * (2 * Real.pi)) •
      (fderiv ℝ τ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := fun p hp => by
    have h1 := ((hτs.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd).mul
      ((((hUs.differentiableOn (by simp)) p hp).differentiableAt
        (hVo.mem_nhds hp)).hasFDerivAt.sub_const ((m : ℝ) * (2 * Real.pi)))
    exact h1.congr_of_eventuallyEq ((hVo.eventually_mem hp).mono fun q hq => hBV q hq)
  have hBs : ContDiff ℝ ∞ B := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ V
    · refine ((((hτs.comp contDiff_snd).contDiffOn.mul
        (hUs.sub (contDiffOn_const (c := (m : ℝ) * (2 * Real.pi))))).contDiffAt
        (hVo.mem_nhds hp))).congr_of_eventuallyEq ?_
      exact (hVo.eventually_mem hp).mono fun q hq => hBV q hq
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hlt : ‖p.2‖ < a := (not_lt.1 hp).trans_lt ha1
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hlt] with q hq
      exact hB0 q (le_of_lt hq)
  set E : ℝ × ℂ → ℝ := fun p => k * p.1 + B p with hE
  have hEs : ContDiff ℝ ∞ E := (contDiff_const.mul contDiff_fst).add hBs
  have hEd : ∀ p v, fderiv ℝ E p v = k * v.1 + fderiv ℝ B p v := fun p v => by
    have h1 : HasFDerivAt E ((k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ + fderiv ℝ B p) p :=
      (hasFDerivAt_fst.const_mul (k : ℝ)).add (hBs.differentiable (by simp) p).hasFDerivAt
    rw [h1.fderiv]
    simp
  set F : ℝ × ℂ → ℂ := fun q => Complex.exp (E q * Complex.I) * (s q.2 * q.2) with hF
  have hFs : ContDiff ℝ ∞ F :=
    ((Complex.ofRealCLM.contDiff.comp hEs).mul contDiff_const).cexp.mul
      ((Complex.ofRealCLM.contDiff.comp (hs.comp contDiff_snd)).mul contDiff_snd)
  have hFper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w) := fun t w => by
    have hBper : B (t + 2 * Real.pi, w) = B (t, w) := by
      simp only [hB]
      split_ifs with h1
      · rw [hUper t w h1]
      · rfl
    simp only [hF, hE, hBper]
    congr 1
    rw [show ((((k : ℝ) * (t + 2 * Real.pi) + B (t, w) : ℝ) : ℂ) * Complex.I) =
      (((k : ℝ) * t + B (t, w) : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨b, F, ha1.trans hab, hbc, hFs, hFper, fun p => ?_, fun t v => ?_, fun p hp => ?_, ?_⟩
  · simp [hF, (hspos p.2).ne']
  · have hev : F =ᶠ[nhds (t, (0 : ℂ))]
        fun q => Complex.exp ((k * q.1 : ℝ) * Complex.I) * q.2 := by
      have h1 : ∀ᶠ q : ℝ × ℂ in nhds (t, 0), s q.2 = 1 :=
        (continuous_snd.tendsto (t, (0 : ℂ))).eventually hs1
      have h2 : ∀ᶠ q : ℝ × ℂ in nhds (t, 0), ‖q.2‖ < a :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖(0 : ℂ)‖ < a by simpa using zero_lt_one.trans ha1)
      filter_upwards [h1, h2] with q hq1 hq2
      simp [hF, hE, hq1, hB0 q hq2.le]
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp ((k * q.1 : ℝ) * Complex.I) * q.2) _
        (t, 0) :=
      ((Complex.ofRealCLM.hasFDerivAt.comp (t, (0 : ℂ))
        (hasFDerivAt_fst.const_mul (k : ℝ))).mul_const Complex.I).cexp.mul hasFDerivAt_snd
    rw [hev.fderiv_eq, h3.fderiv]
    simp
  · have hpV : p ∈ V := (ha1.trans hab).trans_le hp
    simp only [hF, hE, hBV p hpV, hτ1 p.2 hp, one_mul, hsout p.2 (le_of_lt hpV)]
    rw [Complex.real_smul]
    push_cast
    congr 1
    rw [show ((k : ℂ) * (p.1 : ℂ) + ((U p : ℂ) - (m : ℂ) * (2 * (Real.pi : ℂ)))) * Complex.I =
      ((k : ℂ) * (p.1 : ℂ) + (U p : ℂ)) * Complex.I -
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_sub,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  · rintro ⟨t, w⟩ hw0 hwc
    obtain ⟨t', ht', hFt, hFdt⟩ := exists_periodic_representative hFper t w
    simp only [hFt, hFdt]
    -- it is enough to treat a point `p` with first coordinate in a period
    set p : ℝ × ℂ := (t', w) with hp
    have hpos : 0 < s w ^ 2 * ‖w‖ ^ 2 := by
      have := hspos w
      have : 0 < ‖w‖ := norm_pos_iff.2 hw0
      positivity
    have key : ∀ v : ℝ × ℂ, (conj (F p) * fderiv ℝ F p v).im =
        s w ^ 2 * (‖w‖ ^ 2 * ((k : ℝ) * v.1 + fderiv ℝ B p v) + (conj w * v.2).im) := fun v => by
      rw [← hEd]
      exact im_conj_mul_fderiv_exp_mul (hEs.differentiable (by simp) p)
        (hs.differentiable (by simp) _) v
    have hIw : (conj w * (Complex.I * w)).im = ‖w‖ ^ 2 := by
      rw [mul_left_comm, Complex.conj_mul']
      simp [← Complex.ofReal_pow]
    by_contra hall
    push Not at hall
    have e1 := hall (1, 0)
    have e2 := hall (0, Complex.I * w)
    have e3 := hall (0, w)
    simp only [key, mul_one, mul_zero, zero_add, Complex.zero_im, add_zero, hIw] at e1 e2 e3
    have hw3 : (conj w * w).im = 0 := by
      rw [Complex.conj_mul']
      simp [← Complex.ofReal_pow]
    rw [hw3, add_zero] at e3
    by_cases hsmall : ‖w‖ < a
    · have hB' : fderiv ℝ B p = 0 := by
        have : B =ᶠ[nhds p] fun _ => (0 : ℝ) :=
          ((isOpen_lt continuous_snd.norm continuous_const).eventually_mem
            (show p ∈ {q : ℝ × ℂ | ‖q.2‖ < a} from hsmall)).mono fun q hq => hB0 q (le_of_lt hq)
        rw [this.fderiv_eq, fderiv_const_apply]
      rw [hB'] at e2
      simp only [zero_apply, mul_zero, zero_add] at e2
      linarith
    have haw : a ≤ ‖w‖ := not_lt.1 hsmall
    have hpV : p ∈ V := ha1.trans_le haw
    have hBv : ∀ v : ℝ × ℂ, fderiv ℝ B p v = τ w * fderiv ℝ U p v +
        (U p - m * (2 * Real.pi)) * (d p * (2 * inner ℝ w v.2 / (b ^ 2 - a ^ 2))) := fun v => by
      rw [(hBd p hpV).fderiv, ← hτd]
      simp [hp]
    have hi0 : inner ℝ w (Complex.I * w) = 0 := by
      rw [Complex.inner]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hBv] at e1 e2 e3
    simp only [inner_zero_right, hi0, real_inner_self_eq_norm_sq, mul_zero, zero_div,
      add_zero] at e1 e2 e3
    have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw0)
    have hs0 : s w ^ 2 ≠ 0 := pow_ne_zero 2 (hspos w).ne'
    have f1 : T1 p = 0 := by
      simpa [hT1, hp, hs0, hn] using e1
    have f2 : T2 p = 0 := by
      have : s w ^ 2 * ‖w‖ ^ 2 * T2 p = 0 := by
        rw [← e2]
        simp only [hT2, hp]
        ring
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    by_cases hbig : b ≤ ‖w‖
    · simp only [hT1, hT2, hp, hτ1 w hbig, one_mul] at f1 f2
      exact (htan p hpV hwc).elim (fun h' => h' f1) fun h' => h' f2
    have hpZ : p ∈ Z := ⟨⟨ht', mem_closedBall_zero_iff.2 (le_of_not_ge hbig),
      fun h => hsmall (mem_ball_zero_iff.1 h)⟩, f1, f2⟩
    have hle : h p ≤ M := hM ⟨p, hpZ, rfl⟩
    have hdp : 0 < d p := hZd p hpZ
    have f3 : h p = m * (2 * Real.pi) := by
      have := (mul_eq_zero.1 e3).resolve_left hs0
      have := (mul_eq_zero.1 this).resolve_left hn
      have hne : 2 * ‖w‖ ^ 2 * d p ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hn) hdp.ne'
      have hA : τ w * fderiv ℝ U p (0, w) * (b ^ 2 - a ^ 2) / (2 * ‖w‖ ^ 2 * d p) =
          m * (2 * Real.pi) - U p := by
        rw [div_eq_iff hne]
        field_simp at this
        linarith
      change U p + τ w * fderiv ℝ U p (0, w) * (b ^ 2 - a ^ 2) / (2 * ‖w‖ ^ 2 * d p) = _
      rw [hA]
      ring
    linarith

end Knot
