/-
A ribbon disc is parametrised with its point nearest to the centre at the parameter zero.
-/
import Canon.Knot.RibbonKnot
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RadialMorse
import Canon.Lemmas.Knot.SliceDiscOfSurface
import Canon.Lemmas.Manifold.DiscPush
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parametrised ribbon discs

On a parametrisation of a ribbon disc the squared radius is ribbon at every inner parameter: its
critical points are non-degenerate, as those of the radius are, and none is a maximum.  The
parametrisation may be chosen with the point nearest to the centre at `0`, and then the squared
radius grows quadratically there.

## Main results

* `Kirby.ExoticTrace.exists_ribbonParam`: the parametrisation.
-/

open Set Metric Function Filter
open scoped Manifold Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {d : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}

/-- At a critical point the second derivative of a square root is a multiple of that of the
function. -/
theorem fderiv_fderiv_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : ContDiffAt ℝ 2 f x) (hpos : 0 < f x) (h0 : fderiv ℝ f x = 0) :
    fderiv ℝ (fderiv ℝ fun y => √(f y)) x = (1 / (2 * √(f x))) • fderiv ℝ (fderiv ℝ f) x := by
  have he : fderiv ℝ (fun y => √(f y)) =ᶠ[𝓝 x] fun y => (1 / (2 * √(f y))) • fderiv ℝ f y := by
    filter_upwards [(hf.eventually (by simp)), continuousAt_const.eventually_lt
      hf.continuousAt hpos] with y hy hy0
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.sqrt hy0.ne').fderiv
  have hm : DifferentiableAt ℝ (fun y => 2 * √(f y)) x :=
    ((hf.differentiableAt (by norm_num)).sqrt hpos.ne').const_mul 2
  have hc : DifferentiableAt ℝ (fun y => 1 / (2 * √(f y))) x := by
    simp only [one_div]
    exact hm.inv (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 hpos))
  have hu : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.fderiv_eq, fderiv_fun_smul hc hu, h0]
  ext v
  simp

/-- The squared radius on a parametrised ribbon disc is ribbon at the inner parameters. -/
theorem isRibbonAt_of_isRibbonDisc (hS : Knot.IsRibbonDisc K S) (hd : ContDiff ℝ ∞ d)
    (hdi : InjOn d (closedBall 0 1)) (hdd : Injective (fderiv ℝ d z))
    (hdS : d '' closedBall 0 1 = S) (hz : ‖z‖ < 1) (hdz : ‖d z‖ < 1) : IsRibbonAt d z := by
  intro hc
  obtain ⟨-, h0, hmorse, hmax⟩ := hS
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  set f := fun y => ‖d y‖ ^ 2 with hfdef
  have hf : ContDiffAt ℝ 2 f z := ((hd.norm_sq ℝ).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hne : d z ≠ 0 := fun e => h0 (hdS ▸ ⟨z, hzb, e⟩)
  have hpos : 0 < f z := by positivity
  have hinj : Injective (fderiv ℝ (fderiv ℝ f) z) := by
    let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
    have hφ : ContDiffOn ℝ ∞ (d ∘ e) (e ⁻¹' ball 0 1) := (hd.comp e.contDiff).contDiffOn
    have hq : e (e.symm z) = z := e.apply_symm_apply z
    have hφd : Injective (fderiv ℝ (d ∘ e) (e.symm z)) := by
      rw [e.comp_right_fderiv, hq]
      exact hdd.comp e.injective
    have hfe : fderiv ℝ (f ∘ e) (e.symm z) = 0 := by
      rw [e.comp_right_fderiv, hq, hc, ContinuousLinearMap.zero_comp]
    have hfe2 : ContDiffAt ℝ 2 (f ∘ e) (e.symm z) :=
      ((hd.norm_sq ℝ).of_le (WithTop.coe_le_coe.2 le_top)).comp e.contDiff |>.contDiffAt
    have hpos' : 0 < (f ∘ e) (e.symm z) := by rwa [comp_apply, hq]
    have hg : (fun r => ‖(d ∘ e) r‖) = fun r => √((f ∘ e) r) :=
      funext fun r => (Real.sqrt_sq (norm_nonneg _)).symm
    have hcrit : fderiv ℝ (fun r => ‖(d ∘ e) r‖) (e.symm z) = 0 := by
      rw [hg, ((hfe2.differentiableAt (by norm_num)).hasFDerivAt.sqrt hpos'.ne').fderiv, hfe,
        smul_zero]
    have h := hmorse (e ⁻¹' ball 0 1) (d ∘ e) (isOpen_ball.preimage e.continuous) hφ
      (fun r hr => hdS ▸ ⟨e r, ball_subset_closedBall hr, rfl⟩) (e.symm z)
      (by rw [mem_preimage, hq]; exact mem_ball_zero_iff.2 hz) hφd hcrit
    rw [hg, fderiv_fderiv_sqrt hfe2 hpos' hfe] at h
    intro u u' huu
    refine e.symm.injective (h (ContinuousLinearMap.ext fun w => ?_))
    have key := SecondDerivative.fderiv_fderiv_comp (g := f) (ψ := e) (p := e.symm z)
      e.contDiff.contDiffAt (by rwa [hq]) (by rwa [hq])
    simp only [e.fderiv, hq] at key
    simp [key, huu]
  refine ⟨hinj, exists_pos_of_not_isLocalMax hf hc hinj fun hl => ?_⟩
  refine hmax (d z) (hdS ▸ ⟨z, hzb, rfl⟩) hdz ?_
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hl
  have hcl : IsClosed (d '' (closedBall 0 1 \ ball z r)) :=
    (((isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball).image hd.continuous).isClosed
  have hnot : d z ∉ d '' (closedBall 0 1 \ ball z r) := fun ⟨w, hw, e⟩ =>
    hw.2 (hdi hw.1 hzb e ▸ mem_ball_self hr)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hnot)]
    with p hp hp'
  obtain ⟨w, hw, rfl⟩ := hdS.symm ▸ hp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (hball w (by_contra fun h => hp' ⟨w, ⟨hw, h⟩, rfl⟩))

/-- **A parametrised ribbon disc** whose point nearest to the centre has the parameter `0`. -/
theorem exists_ribbonParam (hS : Knot.IsRibbonDisc K S) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      (∀ z, ‖z‖ < 1 → ‖d z‖ < 1) ∧ (∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      (∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ) ∧ (∀ z, ‖z‖ < 1 → IsRibbonAt d z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖d 0‖ ≤ ‖d z‖) ∧ d 0 ≠ 0 ∧
      ∃ c > 0, ∀ᶠ z in 𝓝 0, c * ‖z‖ ^ 2 ≤ ⟪d z, fderiv ℝ d z z⟫_ℝ := by
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdS, hdout⟩ := Knot.IsSlice.exists_disc_of_isSurface hS.1
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hd.continuous.norm.continuousOn
  have hz₀1 : ‖z₀‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 hz₀).lt_of_ne fun e => ?_
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z₀).1 e
    have h : ‖d (Complex.exp (θ * Complex.I))‖ ≤ ‖d 0‖ :=
      isMinOn_iff.1 hmin 0 (mem_closedBall_self zero_le_one)
    rw [hdK, norm_eq_of_mem_sphere] at h
    exact absurd (hdin 0 (by simp)) h.not_gt
  obtain ⟨r, hr₀, hr1⟩ := exists_between hz₀1
  have hr : 0 < r := (norm_nonneg _).trans_lt hr₀
  obtain ⟨Φ, hΦ, hΦ0⟩ := Manifold.exists_isPush_apply_eq (M := ℂ)
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
    (isOpen_ball (x := (0 : ℂ)) (ε := r)) (convex_ball 0 r).isPreconnected (mem_ball_self hr)
    (mem_ball_zero_iff.2 hr₀)
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hfix : ∀ z, r ≤ ‖z‖ → Φ z = z := fun z hz =>
    hΦ.eq_of_notMem (by rw [mem_ball_zero_iff, not_lt]; exact hz)
  have hin : ∀ z, ‖z‖ < 1 → ‖Φ z‖ < 1 := fun z hz => not_le.1 fun h => by
    have e : Φ z = z := Φ.injective (hfix _ (hr1.le.trans h))
    rw [e] at h
    linarith
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_closedBall_zero_iff.2 (hin z h).le
    · rwa [hfix z (h ▸ hr1.le)]
  have hbij : ∀ z, Bijective (fderiv ℝ Φ z) := fun z => by
    rw [← mfderiv_eq_fderiv]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).bijective
  have hdd' : ∀ z, fderiv ℝ (d ∘ Φ) z = (fderiv ℝ d (Φ z)).comp (fderiv ℝ Φ z) := fun z =>
    fderiv_comp z (hd.differentiable (by simp) _) (hΦc.differentiable (by simp) z)
  have hrib : ∀ z, ‖z‖ < 1 → IsRibbonAt (d ∘ Φ) z := fun z hz =>
    (isRibbonAt_of_isRibbonDisc hS hd hdi (hdd _ (mem_closedBall_zero_iff.2 (hin z hz).le)) hdS
      (hin z hz) (hdin _ (hin z hz))).comp (hd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (hΦc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hbij z)
  have hmin' : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(d ∘ Φ) 0‖ ≤ ‖(d ∘ Φ) z‖ := fun z hz => by
    simp only [comp_apply, hΦ0]
    exact isMinOn_iff.1 hmin _ (hle z hz)
  have hne : (d ∘ Φ) 0 ≠ 0 := fun e =>
    hS.2.1 (hdS ▸ ⟨Φ 0, hle 0 (mem_closedBall_self zero_le_one), e⟩)
  refine ⟨d ∘ Φ, hd.comp hΦc, hdi.comp Φ.injective.injOn hle, fun z hz => ?_,
    fun z hz => hdin _ (hin z hz), fun θ => ?_, fun z hz => ?_, hrib, hmin', hne, ?_⟩
  · rw [hdd']
    exact (hdd _ (hle z hz)).comp (hbij z).1
  · rw [comp_apply, hfix _ (by rw [Complex.norm_exp_ofReal_mul_I]; exact hr1.le), hdK]
  · have he : d ∘ Φ =ᶠ[𝓝 z] d := by
      filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hz ▸ hr1))] with y hy
      rw [comp_apply, hfix y (le_of_lt hy)]
    rw [he.fderiv_eq, he.self_of_nhds]
    exact hdout z hz
  · have hlm : IsLocalMin (fun z => ‖(d ∘ Φ) z‖ ^ 2) 0 :=
      mem_of_superset (closedBall_mem_nhds (0 : ℂ) one_pos) fun z hz =>
        pow_le_pow_left₀ (norm_nonneg _) (hmin' z hz) 2
    obtain ⟨c, hc, hgrow⟩ := exists_growth_of_isLocalMin
      (((hd.comp hΦc).norm_sq ℝ).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt hlm
      (hrib 0 (by simp) hlm.fderiv_eq_zero).1
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [hgrow] with y hy
    rw [sub_zero, ((hd.comp hΦc).differentiable (by simp) y).hasFDerivAt.norm_sq.fderiv] at hy
    simp at hy
    simp only [comp_apply]
    linarith

end Kirby.ExoticTrace

end
