/-
The norm of a frame of the prequantum line bundle along curves of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.FormField

/-!
# The norm of a frame along curves of representations

The logarithm of the norm of a frame of the prequantum line bundle changes along a smooth curve of
representations, which may be reducible at its ends, by the real part of the integral of the
connection form.  For the homogeneous coordinates of the moduli space of genus two the form is that
of the Szegő kernels.

## Main results

* `FurtherTheory.Faithful.isFormField_szegoDiagonal`: the constant terms of the Szegő kernels.
* `FurtherTheory.Faithful.IsSolutionAt.isPotentialFrame`: a coordinate is a frame off its zeros.
* `FurtherTheory.Faithful.IsPotentialFrame.abs_log_norm_sub_le`: the estimate along curves.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- **The constant terms of the Szegő kernels** form a field off the classes with spinors. -/
theorem isFormField_szegoDiagonal {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) : IsFormField (T := ℝ) (fun _ => h) univ (spinorLocus h)ᶜ
      fun _ ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ)) := by
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  have hS : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0),
      Quotient.mk'' ρ ∈ (spinorLocus h)ᶜ →
      IsSzegoKernel (markingHom h) (surfaceHom ρ) (szegoKernel (markingHom h) (surfaceHom ρ)) :=
    fun ρ hρ => (mk_notMem_spinorLocus.1 hρ).isSzegoKernel hp hfree
  refine ⟨fun _ _ ρ hρ => isVarietyForm_of_moebius hg hh (fun z hz =>
    ((hS ρ hρ).differentiableAt_szegoDiagonal hz).differentiableWithinAt) fun γ z hz =>
      (hS ρ hρ).szegoDiagonal_moebius γ hz, fun _ _ ρ hρ z hz =>
        (hS ρ hρ).trace_szegoDiagonal hp hfree hz, fun _ _ ρ hρ k z hz => ?_,
    fun _ _ ρ hρ z hz => isEntrySmoothAt_szegoDiagonal (h := fun _ : ℝ => h) hg (fun _ => hh)
      (fun _ _ _ => contDiffAt_const) hρ hz⟩
  have e : (Quotient.mk'' (ConjAct.toConjAct k • ρ) : SpecialUnitaryModuli g 2 0) =
    Quotient.mk'' ρ := Quotient.sound ⟨ConjAct.toConjAct k, rfl⟩
  exact szegoDiagonal_conj (hS ρ hρ) (hS (ConjAct.toConjAct k • ρ) (e ▸ hρ)) hp hfree
    (Matrix.mem_unitaryGroup_iff.1 k.2.1)
      (fun γ => congrArg Subtype.val (surfaceHom_smul ρ (ConjAct.toConjAct k) γ)) hz

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **A homogeneous coordinate is a frame** of the line bundle off its zeros. -/
theorem IsSolutionAt.isPotentialFrame {m : ℕ} {b : Fin m} {D : Set (SpecialUnitaryModuli g n d)}
    {c : SpecialUnitaryModuli g n d → Fin m → ℂ}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {f : Q.Total → Fin m → ℂ} (hf : ∀ x, IsSolutionAt Q b D c β f x)
    (hs : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ fun q : IrrTotal Q => f q.1) :
    IsPotentialFrame Q Dᶜ β fun p => f p b where
  continuousOn := fun p _ =>
    ((continuous_apply b).continuousAt.comp ((hf _).continuousAt p rfl)).continuousWithinAt
  ne_zero := fun p hp => (hf _).base_ne_zero rfl hp
  smul_mul := fun u p _ => by
    rw [mul_comm]
    exact congrFun ((hf _).smul_eq u p rfl) b
  contMDiffAt := fun p _ => (contDiff_apply ℝ ℂ b).contMDiff.contMDiffAt.comp p hs.contMDiffAt
  cov_eq := fun p hp v => (hf _).cov_eq p rfl hp v

/-- **The norm of a frame along a curve** that is irreducible between its ends: its logarithm
changes at most by the largest value of the connection form on the velocities. -/
theorem IsPotentialFrame.abs_log_norm_sub_le {O : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    {c : ℝ → Q.Total} {f : ℝ → ℂ} (h : IsHorizontalLift Q β γ c f)
    (hO : ∀ t ∈ Icc (0 : ℝ) 1, Q.proj (c t) ∈ O)
    (hI : ∀ t ∈ Ioo (0 : ℝ) 1, Q.proj (c t) ∈ irreducibleModuli g n d) {δ : ℝ}
    (hδ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ δ) :
    |Real.log ‖s (c 1)‖ - Real.log ‖s (c 0)‖| ≤ δ := by
  have hc : ContinuousOn (fun t => Real.log ‖s (c t)‖) (Icc 0 1) :=
    ((hs.continuousOn.comp h.continuous.continuousOn hO).norm).log fun t ht =>
      norm_ne_zero_iff.2 (hs.ne_zero _ (hO t ht))
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      |Real.log ‖s (c u)‖ - Real.log ‖s (c t)‖| ≤ δ := fun t ht u hu => by
    have hI' : ∀ t ∈ Ioo (0 : ℝ) 1, Q.proj (c t) ∈ O ∩ irreducibleModuli g n d := fun t ht =>
      ⟨hO t (Ioo_subset_Icc_self ht), hI t ht⟩
    have h0 := fun {t} ht => norm_ne_zero_iff.2 (hs.ne_zero _ (hI' t ht).1)
    have h1 := congrArg (fun x => Real.log ‖x‖)
      (hs.div_eq h isOpen_Ioo isPreconnected_Ioo hI' ht hu)
    simp only [norm_div, Complex.norm_exp] at h1
    rw [Real.log_div (Real.exp_ne_zero _) (h0 hu), Real.log_div (Real.exp_ne_zero _) (h0 ht),
      Real.log_exp, Real.log_exp] at h1
    have h2 := intervalIntegral.integral_interval_sub_left (μ := MeasureTheory.volume)
      (h.continuous_form.intervalIntegrable 0 u) (h.continuous_form.intervalIntegrable 0 t)
    have h3 : Real.log ‖s (c u)‖ - Real.log ‖s (c t)‖ = (∫ x in t..u, f x).re := by
      rw [← h2, Complex.sub_re]
      linarith
    rw [h3]
    refine (Complex.abs_re_le_norm _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      fun x hx => hδ x ?_).trans ?_)
    · rw [uIoc, mem_Ioc] at hx
      exact ⟨(lt_min ht.1 hu.1).trans hx.1, hx.2.trans_lt (max_lt ht.2 hu.2)⟩
    · have h4 : |u - t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2, hu.1], by linarith [ht.1, hu.2]⟩
      exact mul_le_of_le_one_right ((norm_nonneg _).trans (hδ t ht)) h4
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
    tendsto_id.mono_right ((nhdsWithin_Ioo_eq_nhdsGT one_pos).ge.trans
      (nhdsWithin_mono _ Ioo_subset_Icc_self))
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h2 : Continuous fun t : ℝ => 1 - t := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine le_of_tendsto (((hc 1 (by simp)).tendsto.comp h1).sub
    ((hc 0 (by simp)).tendsto.comp h0)).abs ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
    key t ht (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end FurtherTheory.Faithful

end
