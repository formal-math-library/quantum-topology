/-
Homeomorphisms of the plane with a given dilatation off the real line: existence.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Basic
import Canon.Lemmas.MeasurableRiemannMapping.SmoothSolution
import Canon.Lemmas.MeasurableRiemannMapping.Subsequence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Solutions of the Beltrami equation off the real line

A coefficient of modulus at most `k < 1` that is smooth off the real line is, on compact sets off
the line, eventually equal to smooth coefficients of compact support.  The normalised solutions of
these have a subsequence converging uniformly on discs to a homeomorphism.  In isothermal
coordinates the approximants are holomorphic, so the limit is holomorphic in them: it is smooth off
the line and has the given dilatation there.

## Main results

* `Kleinian.Uniformisation.exists_comp_coordinate`: solutions are holomorphic in coordinates.
* `Kleinian.Uniformisation.exists_lineSolution_of_smooth`: existence from the smooth case.
-/

open Complex Filter Function Metric Set Topology
open StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace Kleinian.Uniformisation

/-- A `C¹` function with the dilatation of an injective coordinate `g` is, composed with the inverse
of the coordinate, holomorphic. -/
theorem exists_comp_coordinate {μ e g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 1 g V) (hinj : InjOn g V)
    (hpos : ∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z))
    (hbel : ∀ z ∈ V, wirtingerBar g z = μ z * wirtinger g z) (he : ContDiffOn ℝ 1 e V)
    (hebel : ∀ z ∈ V, wirtingerBar e z = μ z * wirtinger e z) :
    DifferentiableOn ℂ (e ∘ invFunOn g V) (g '' V) := by
  rintro _ ⟨z, hz, rfl⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hVz : V ∈ 𝓝 z := hV.mem_nhds hz
  have hgd : DifferentiableAt ℝ g z := (hg.differentiableOn one_ne_zero).differentiableAt hVz
  have hdet : (fderiv ℝ g z).det ≠ 0 := by rw [det_fderiv]; linarith [hpos z hz]
  set inv := invFunOn g V
  have hli : ∀ y ∈ V, inv (g y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  set L : ℂ ≃L[ℝ] ℂ := ((fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ).equivOfDetNeZero hdet).toContinuousLinearEquiv
  have hgs : HasStrictFDerivAt g (L : ℂ →L[ℝ] ℂ) z :=
    (hg.contDiffAt hVz).hasStrictFDerivAt one_ne_zero
  have hinvd : HasFDerivAt inv (L.symm : ℂ →L[ℝ] ℂ) (g z) :=
    (hgs.to_local_left_inverse (g := inv)
      (eventually_of_mem hVz hli)).hasFDerivAt
  have hed : DifferentiableAt ℝ e z := (he.differentiableOn one_ne_zero).differentiableAt hVz
  have hkd : DifferentiableAt ℝ (e ∘ inv) (g z) :=
    DifferentiableAt.comp (g z) (by rw [hli z hz]; exact hed) hinvd.differentiableAt
  refine differentiableAt_of_wirtingerBar_eq_zero hkd ?_
  -- differentiate `e = (e ∘ inv) ∘ g`
  have heq : e =ᶠ[𝓝 z] (e ∘ inv) ∘ g := by
    filter_upwards [hVz] with y hy
    simp [hli y hy]
  obtain ⟨e1, e2⟩ := wirtinger_congr heq
  obtain ⟨c1, c2⟩ := wirtinger_comp hkd hgd
  have h := hebel z hz
  rw [e1, e2, c1, c2, hbel z hz] at h
  set a := wirtinger g z
  set A := wirtingerBar g z
  have hA : A = μ z * a := hbel z hz
  have hdiff : wirtingerBar (e ∘ inv) (g z) *
      ((starRingEnd ℂ) a - μ z * (starRingEnd ℂ) (μ z * a)) = 0 := by linear_combination h
  refine (mul_eq_zero.1 hdiff).resolve_right fun h0 => ?_
  have h1 : ((normSq a - normSq A : ℝ) : ℂ) = a * ((starRingEnd ℂ) a -
      μ z * (starRingEnd ℂ) (μ z * a)) := by
    rw [ofReal_sub, normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, hA]
    ring
  rw [h0, mul_zero, ofReal_eq_zero] at h1
  linarith [hpos z hz]

/-- The part of the plane on which the `n`-th truncated coefficient agrees with the given one. -/
def agreementSet (n : ℕ) : Set ℂ :=
  {z | 2 < (((n : ℝ) + 1) * z.im) ^ 2} ∩ ball 0 (n + 1)

/-- The agreement sets are open. -/
theorem isOpen_agreementSet (n : ℕ) : IsOpen (agreementSet n) :=
  (isOpen_lt continuous_const ((continuous_const.mul continuous_im).pow 2)).inter isOpen_ball

/-- The agreement sets increase. -/
theorem agreementSet_mono {m n : ℕ} (h : m ≤ n) : agreementSet m ⊆ agreementSet n := by
  rintro z ⟨h1, h2⟩
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  refine ⟨?_, ball_subset_ball (by linarith) h2⟩
  simp only [mem_ofPred_eq, mul_pow] at h1 ⊢
  exact h1.trans_le (by gcongr)

/-- A point off the line lies in an agreement set. -/
theorem exists_mem_agreementSet {z : ℂ} (hz : z ∈ offLine) : ∃ n, z ∈ agreementSet n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ (2 / |z.im|))
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hn
  have him : 0 < |z.im| := abs_pos.2 hz
  rw [div_lt_iff₀ him] at h2
  refine ⟨n, ?_, mem_ball_zero_iff.2 (by linarith)⟩
  have h3 : 2 < |((n : ℝ) + 1) * z.im| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
    nlinarith
  simp only [mem_ofPred_eq]
  rw [← sq_abs]
  nlinarith

/-- A coefficient smooth off the line is approximated by smooth compactly supported ones of no
larger modulus, which agree with it on the agreement sets. -/
theorem exists_smooth_truncations {μ : ℂ → ℂ} {k : ℝ} (hμ : ContDiffOn ℝ ∞ μ offLine)
    (hk : ∀ z, ‖μ z‖ ≤ k) :
    ∃ ν : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (ν n)) ∧ (∀ n, HasCompactSupport (ν n)) ∧
      (∀ n z, ‖ν n z‖ ≤ k) ∧ ∀ m n, m ≤ n → EqOn (ν n) μ (agreementSet m) := by
  let bump : ℕ → ContDiffBump (0 : ℂ) := fun n => ⟨n + 1, n + 2, by positivity, by linarith⟩
  let χ : ℕ → ℂ → ℝ := fun n z =>
    Real.smoothTransition ((((n : ℝ) + 1) * z.im) ^ 2 - 1) * bump n z
  have hχ : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul imCLM.contDiff).pow 2).sub contDiff_const)).mul (bump n).contDiff
  have hχb : ∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1 := fun n z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (bump n).nonneg,
      mul_le_one₀ (Real.smoothTransition.le_one _) (bump n).nonneg (bump n).le_one⟩
  refine ⟨fun n z => (χ n z : ℂ) * μ z, fun n => contDiff_iff_contDiffAt.2 fun z => ?_, fun n => ?_,
    fun n z => ?_, fun m n hmn z hz => ?_⟩
  · by_cases hz : z.im = 0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h : ∀ᶠ w in 𝓝 z, (((n : ℝ) + 1) * w.im) ^ 2 < 1 :=
        ((continuous_const.mul continuous_im).pow 2).continuousAt.eventually_lt_const (by simp [hz])
      filter_upwards [h] with w hw
      simp [χ, Real.smoothTransition.zero_of_nonpos
        (show (((n : ℝ) + 1) * w.im) ^ 2 - 1 ≤ 0 by linarith)]
    · exact (ofRealCLM.contDiff.comp (hχ n)).contDiffAt.mul
        (hμ.contDiffAt (isOpen_offLine.mem_nhds hz))
  · refine (((bump n).hasCompactSupport.mul_left).comp_left ofReal_zero).mul_right
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (hχb n z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχb n z).2).trans (hk z)
  · obtain ⟨h1, h2⟩ := agreementSet_mono hmn hz
    simp only [mem_ofPred_eq] at h1
    simp [χ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ (((n : ℝ) + 1) * z.im) ^ 2 - 1 by linarith),
      (bump n).one_of_mem_closedBall (ball_subset_closedBall h2)]

/-- **Existence from the smooth case.** If smooth coefficients of compact support and modulus at
most `k` have normalised solutions, a coefficient of modulus at most `k` that is smooth off the
real line is the dilatation there of a homeomorphism of the plane fixing `0` and `1`, smooth off
the line. -/
theorem exists_lineSolution_of_smooth {μ : ℂ → ℂ} {k : ℝ} (hk1 : k < 1)
    (hμ : ContDiffOn ℝ ∞ μ offLine) (hk : ∀ z, ‖μ z‖ ≤ k)
    (hsol : ∀ ν : ℂ → ℂ, ContDiff ℝ ∞ ν → HasCompactSupport ν → (∀ z, ‖ν z‖ ≤ k) →
      ∃ e : ℂ ≃ₜ ℂ, MeasurableRiemann.IsNormalised k e ∧
        ∀ z, wirtingerBar e z = ν z * wirtinger e z) :
    ∃ h : ℂ ≃ₜ ℂ, h 0 = 0 ∧ h 1 = 1 ∧ ContDiffOn ℝ ∞ h offLine ∧
      IsDilatationOn μ h offLine := by
  obtain ⟨ν, hνs, hνc, hνb, hνeq⟩ := exists_smooth_truncations hμ hk
  choose e he heq using fun n => hsol (ν n) (hνs n) (hνc n) (hνb n)
  obtain ⟨F, φ, hφ, hF0, hF1, hlim⟩ := MeasurableRiemann.exists_subseq_tendsto_homeomorph
    ((norm_nonneg _).trans (hk 0)) hk1 he
  refine ⟨F, hF0, hF1, ?_⟩
  suffices h : ∀ z₀ ∈ offLine, ∃ V, IsOpen V ∧ z₀ ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      IsDilatationOn μ F V by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      obtain ⟨V, hV, hzV, hs, hd⟩ := h z hz
    · exact ((hs z hzV).contDiffAt (hV.mem_nhds hzV)).contDiffWithinAt
    · exact ((hd.contDiffOn z hzV).contDiffAt (hV.mem_nhds hzV)).contDiffWithinAt
    · exact hd.normSq_lt z hzV
    · exact hd.equation z hzV
  intro z₀ hz₀
  obtain ⟨N, hN⟩ := exists_mem_agreementSet hz₀
  obtain ⟨g, V₀, hV₀, hz₀V, -, hg, hgi, hgpos, hgbel⟩ :=
    MeasurableRiemannMapping.exists_coordinate (hνs N) (fun z => (hνb N z).trans_lt hk1) z₀
  set V := V₀ ∩ agreementSet N
  have hV : IsOpen V := hV₀.inter (isOpen_agreementSet N)
  have hg' : ContDiffOn ℝ ∞ g V := hg.mono inter_subset_left
  have hg1 : ContDiffOn ℝ 1 g V := hg'.of_le (by simp)
  have hpos : ∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z) :=
    fun z hz => hgpos z hz.1
  have hinj : InjOn g V := hgi.mono inter_subset_left
  have hbel : ∀ z ∈ V, wirtingerBar g z = μ z * wirtinger g z := fun z hz => by
    rw [hgbel z hz.1, hνeq N N le_rfl hz.2]
  set inv := invFunOn g V
  have hW : IsOpen (g '' V) :=
    IsHolomorphicInCoordinates.isOpen_image_of_normSq_lt hV hg1 hpos
  have hevhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (e (φ n) ∘ inv) (g '' V) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    refine exists_comp_coordinate hV hg1 hinj hpos hbel (he (φ n)).contDiff.contDiffOn
      fun z hz => ?_
    rw [heq (φ n) z, hνeq N (φ n) (hn.trans (hφ.id_le n)) hz.2]
  have hconv : TendstoUniformlyOn (fun n => e (φ n) ∘ inv) (F ∘ inv) atTop (g '' V) := by
    refine (((hlim (N + 1)).1.comp inv)).mono ?_
    rintro w ⟨z, hz, rfl⟩
    simp only [mem_preimage, inv, hinj.leftInvOn_invFunOn hz]
    exact ball_subset_closedBall hz.2.2
  have hkd : DifferentiableOn ℂ (F ∘ inv) (g '' V) :=
    hconv.tendstoLocallyUniformlyOn.differentiableOn hevhol hW
  have hFk : EqOn F ((F ∘ inv) ∘ g) V := fun z hz => by
    simp only [inv, comp_apply, hinj.leftInvOn_invFunOn hz]
  have hkinj : InjOn (F ∘ inv) (g '' V) :=
    F.injective.comp_injOn (invFunOn_injOn_image g V)
  have hs : ContDiffOn ℝ ∞ F V :=
    ((((hkd.contDiffOn hW).restrict_scalars ℝ).comp hg' (mapsTo_image g V)).congr hFk)
  refine ⟨V, hV, ⟨hz₀V, hN⟩, hs, hs.of_le (by simp), ?_, ?_⟩ <;>
    intro z hz <;>
    have hd := hkd.differentiableAt (hW.mem_nhds (mem_image_of_mem g hz)) <;>
    obtain ⟨e1, e2⟩ := wirtinger_congr (hFk.eventuallyEq_of_mem (hV.mem_nhds hz)) <;>
    obtain ⟨c1, c2⟩ := wirtinger_comp (hd.restrictScalars ℝ)
      ((hg1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz)) <;>
    obtain ⟨k1, k2⟩ := wirtinger_of_differentiableAt hd <;>
    rw [e1, e2, c1, c2, k1, k2, zero_mul, zero_mul, add_zero, add_zero]
  · rw [normSq_mul, normSq_mul]
    exact mul_lt_mul_of_pos_left (hpos z hz)
      (normSq_pos.2 (deriv_ne_zero_of_injOn hW hkd hkinj (mem_image_of_mem g hz)))
  · rw [hbel z hz]
    ring

end Kleinian.Uniformisation
