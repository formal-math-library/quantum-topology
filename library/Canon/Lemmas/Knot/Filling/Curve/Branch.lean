/-
The zero set at a simple branch point.
-/
import Canon.Lemmas.Knot.Filling.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Simple branch points

Where `G = 0`, `∂₂ G = 0`, `∂₁ G ≠ 0` and `∂₂² G ≠ 0`, the zero set of `G : ℂ × ℂ → ℂ` is a double
sheet whose two points over a small circle differ by nearly `a √ρ e^{iθ/2}`.

* `Knot.Filling.branchAt_zeroSet`: such a point is a branch point of the zero set.
-/

open Topology Filter
open scoped ContDiff

noncomputable section

namespace Knot.Filling

/-- The first coordinate as a function of the second near a zero where the first derivative is
not zero. -/
theorem exists_graph {G : ℂ × ℂ → ℂ} (hG : ContDiff ℂ ∞ G) {x : ℂ × ℂ} (hx : G x = 0)
    (h2 : fderiv ℂ G x (0, 1) = 0) (h1 : fderiv ℂ G x (1, 0) ≠ 0)
    (h22 : fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x.2 ∧ g x.2 = x.1 ∧ deriv g x.2 = 0 ∧
      deriv (deriv g) x.2 ≠ 0 ∧ ∀ᶠ y in 𝓝 x, G y = 0 ↔ g y.2 = y.1 := by
  let sw : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  set F : ℂ × ℂ → ℂ := G ∘ sw with hF
  have hFd : ContDiff ℂ ∞ F := hG.comp sw.contDiff
  have hfd : ∀ y, fderiv ℂ F y =
      (fderiv ℂ G (sw y)).comp (sw : ℂ × ℂ →L[ℂ] ℂ × ℂ) := fun y =>
    sw.comp_right_fderiv
  set y₀ : ℂ × ℂ := (x.2, x.1) with hy₀
  have hinv : (fderiv ℂ F y₀ ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1), ContinuousLinearMap.ext_ring ?_⟩
    simp [hfd, sw, hy₀]
  have hF1 : ContDiffAt ℂ ∞ F y₀ := hFd.contDiffAt
  set g := hF1.implicitFunction (by simp) hinv with hg
  have hgC : ContDiffAt ℂ ∞ g x.2 := hF1.contDiffAt_implicitFunction (by simp) hinv
  have hg0 : g x.2 = x.1 := hF1.implicitFunction_apply_self (by simp) hinv
  have hgA : AnalyticAt ℂ g x.2 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(hgC.of_le (m := 1) (mod_cast le_top)).eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hiff : ∀ᶠ y in 𝓝 x, G y = 0 ↔ g y.2 = y.1 := by
    have h := hF1.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have e : F y₀ = 0 := by simpa [F, sw, y₀] using hx
    have hsw : Tendsto sw (𝓝 x) (𝓝 y₀) := sw.continuous.tendsto' _ _ (by simp [sw, y₀]; rfl)
    filter_upwards [hsw.eventually h] with y hy
    rw [e] at hy
    simpa [F, sw] using hy
  have hzero : ∀ᶠ z in 𝓝 x.2, G (g z, z) = 0 := by
    have h := hF1.eventually_apply_implicitFunction (by simp) hinv
    filter_upwards [h] with z hz
    simpa [F, sw, y₀, hx] using hz
  -- the derivative of the implicit equation
  have hder : ∀ᶠ z in 𝓝 x.2, fderiv ℂ G (g z, z) (deriv g z, 1) = 0 := by
    filter_upwards [hzero.eventually_nhds, hgA.eventually_analyticAt] with z hz hgz
    have h := ((hG.differentiable (by simp)) (g z, z)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => (g z, z)) z (HasDerivAt.prodMk hgz.differentiableAt.hasDerivAt (hasDerivAt_id z))
    exact h.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hz)
  have hlin : ∀ (p : ℂ × ℂ) (v : ℂ),
      fderiv ℂ G p (v, 1) = v * fderiv ℂ G p (1, 0) + fderiv ℂ G p (0, 1) := fun p v => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hg1 : deriv g x.2 = 0 := by
    have h := hder.self_of_nhds
    rw [hlin, hg0, Prod.mk.eta, h2, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right h1
  refine ⟨g, hgA, hg0, hg1, fun hg2 => h22 ?_, hiff⟩
  -- differentiate once more
  have hA : ∀ v : ℂ × ℂ, ContDiff ℂ 1 fun p => fderiv ℂ G p v := fun v =>
    (hG.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const
  have hcurve : HasDerivAt (fun z => (g z, z)) ((0 : ℂ), (1 : ℂ)) x.2 := by
    have h := HasDerivAt.prodMk hgA.differentiableAt.hasDerivAt (hasDerivAt_id x.2)
    rwa [hg1] at h
  have ha : ∀ v : ℂ × ℂ, HasDerivAt (fun z => fderiv ℂ G (g z, z) v)
      (fderiv ℂ (fun p => fderiv ℂ G p v) x (0, 1)) x.2 := fun v => by
    have h := ((hA v).differentiable (by simp) (g x.2, x.2)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => (g z, z)) x.2 hcurve
    simp only [hg0] at h
    exact h
  have hsum := ((hgA.deriv.differentiableAt.hasDerivAt).mul (ha (1, 0))).add (ha (0, 1))
  simp only [hg2, hg1, zero_mul, zero_add] at hsum
  refine hsum.unique ((hasDerivAt_const x.2 (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [hder] with z hz
  rw [hlin] at hz
  exact hz

/-- An analytic function with a double zero is the square of a coordinate. -/
theorem exists_eq_sq {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (h0 : f c = 0)
    (h1 : deriv f c = 0) (h2 : deriv (deriv f) c ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ c ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧ ∀ᶠ z in 𝓝 c, f z = ψ z ^ 2 := by
  set k := dslope (dslope f c) c with hk
  obtain ⟨p, hp⟩ := hf
  have hk' : AnalyticAt ℂ k c := ⟨_, hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope⟩
  have hfk : ∀ z, f z = (z - c) ^ 2 * k z := fun z => by
    have e1 := sub_smul_dslope f c z
    have e2 := sub_smul_dslope (dslope f c) c z
    rw [dslope_same, h1, sub_zero] at e2
    rw [h0, sub_zero] at e1
    rw [← e1, ← e2, smul_eq_mul, smul_eq_mul, sq, hk]
    ring
  have hk0 : k c ≠ 0 := fun hk0 => h2 <| by
    have hd : deriv f =ᶠ[𝓝 c] fun z => (z - c) * (2 * k z + (z - c) * deriv k z) := by
      filter_upwards [hk'.eventually_analyticAt] with z hz
      rw [show f = fun z => (z - c) ^ 2 * k z from funext hfk]
      refine (((hasDerivAt_id z).sub_const c).pow 2 |>.mul hz.differentiableAt.hasDerivAt).deriv.trans
        ?_
      simp
      ring
    rw [hd.deriv_eq]
    refine (((hasDerivAt_id c).sub_const c).mul ((hk'.differentiableAt.hasDerivAt.const_mul 2).add
      (((hasDerivAt_id c).sub_const c).mul hk'.deriv.differentiableAt.hasDerivAt))).deriv.trans ?_
    simp [hk0]
  set c₀ : ℂ := k c ^ (2⁻¹ : ℂ)
  set s : ℂ → ℂ := fun z => c₀ * (k z / k c) ^ (2⁻¹ : ℂ)
  have hc₀ : c₀ ^ 2 = k c := Complex.cpow_nat_inv_pow (k c) two_ne_zero
  have hs : AnalyticAt ℂ s c := analyticAt_const.mul
    ((hk'.div analyticAt_const hk0).cpow analyticAt_const (by simp [hk0]))
  refine ⟨fun z => (z - c) * s z, (analyticAt_id.sub analyticAt_const).mul hs, by simp, ?_, ?_⟩
  · show deriv (fun z => (id z - c) * s z) c ≠ 0
    rw [(((hasDerivAt_id c).sub_const c).fun_mul hs.differentiableAt.hasDerivAt).deriv]
    have : c₀ ≠ 0 := fun e => hk0 (by rw [← hc₀, e]; simp)
    simp [s, hk0, this]
  · refine Eventually.of_forall fun z => ?_
    have e : ((k z / k c) ^ (2⁻¹ : ℂ)) ^ 2 = k z / k c := Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [hfk]
    simp only [s, mul_pow, hc₀, e]
    field_simp

/-- A curve close to `θ ↦ a √ρ e^{iθ/2}` with its derivative turns from the upper to the lower
half plane through the left one. -/
theorem exists_turn {D : ℝ → ℂ} {D' : ℝ → ℂ} (hD : ∀ θ, HasDerivAt D (D' θ) θ)
    (hodd : ∀ θ, D (θ + 2 * Real.pi) = -D θ) {A α r κ : ℝ} (hr : 0 < r) (hA : 4 * κ < A)
    (hclose : ∀ θ : ℝ, ‖D θ - (r * A : ℝ) * Complex.exp (((θ / 2 + α : ℝ) : ℂ) * Complex.I)‖ ≤ κ * r)
    (hclose' : ∀ θ : ℝ, ‖D' θ - Complex.I / 2 * ((r * A : ℝ) *
      Complex.exp (((θ / 2 + α : ℝ) : ℂ) * Complex.I))‖ ≤ κ * r) :
    ∃ φ : ℝ, (∀ θ ∈ Set.Icc φ (φ + 2 * Real.pi), (D θ).re ≤ 0) ∧ (D φ).re = 0 ∧ 0 < (D φ).im := by
  have hπ := Real.pi_pos
  have hκ : 0 ≤ κ := by
    by_contra h
    push Not at h
    linarith [mul_neg_of_neg_of_pos h hr, (norm_nonneg _).trans (hclose 0)]
  have hrA : 0 < r * A := mul_pos hr (by linarith)
  have hre : ∀ θ : ℝ, |(D θ).re - r * A * Real.cos (θ / 2 + α)| ≤ κ * r ∧
      |(D θ).im - r * A * Real.sin (θ / 2 + α)| ≤ κ * r ∧
      |(D' θ).re + r * A * Real.sin (θ / 2 + α) / 2| ≤ κ * r := fun θ => by
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans (hclose θ))
      simp [Complex.exp_re, Complex.exp_im]
    · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans (hclose θ))
      simp [Complex.exp_re, Complex.exp_im]
    · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans (hclose' θ))
      simp [Complex.exp_re, Complex.exp_im]
      ring_nf
  set lo := Real.pi / 2 - 2 * α
  have hcos : (1 / 2 : ℝ) < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    linarith [Real.one_lt_sqrt_two]
  have hsin : ∀ θ ∈ Set.Icc lo (lo + Real.pi), (1 / 2 : ℝ) < Real.sin (θ / 2 + α) := fun θ hθ => by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs]
    refine hcos.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_)
    simp only [lo] at hθ
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2]
  have hanti : StrictAntiOn (fun θ => (D θ).re) (Set.Icc lo (lo + Real.pi)) := by
    have hd : ∀ θ, HasDerivAt (fun θ => (D θ).re) ((D' θ).re) θ := fun θ =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hD θ)
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun θ _ => (hd θ).continuousAt.continuousWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have h1 := abs_le.1 (hre θ).2.2
    have h2 := mul_lt_mul_of_pos_left (hsin θ ⟨hθ.1.le, hθ.2.le⟩) hrA
    linarith [h1.2, mul_lt_mul_of_pos_left hA hr]
  have hleft : 0 < (D lo).re := by
    have h1 := abs_le.1 (hre lo).1
    have h2 := mul_lt_mul_of_pos_left hcos hrA
    rw [show lo / 2 + α = Real.pi / 4 by simp only [lo]; ring] at h1
    linarith [h1.1, mul_lt_mul_of_pos_left hA hr]
  have hmid : ∀ θ ∈ Set.Icc (lo + Real.pi) (lo + 2 * Real.pi), (D θ).re < 0 := fun θ hθ => by
    have h1 := abs_le.1 (hre θ).1
    have h3 : Real.cos (θ / 2 + α) < -(1 / 2) := by
      rw [show θ / 2 + α = θ / 2 + α - Real.pi + Real.pi by ring, Real.cos_add_pi, neg_lt_neg_iff,
        ← Real.cos_abs]
      refine hcos.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_)
      simp only [lo] at hθ
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    have h2 := mul_lt_mul_of_pos_left h3 hrA
    linarith [h1.2, mul_lt_mul_of_pos_left hA hr]
  have hcont : ContinuousOn (fun θ => (D θ).re) (Set.Icc lo (lo + Real.pi)) := fun θ _ =>
    (Complex.continuous_re.continuousAt.comp (hD θ).continuousAt).continuousWithinAt
  obtain ⟨φ, hφI, hφ⟩ := intermediate_value_Icc' (by linarith) hcont
    (show (0 : ℝ) ∈ Set.Icc ((D (lo + Real.pi)).re) ((D lo).re) from
      ⟨(hmid _ ⟨le_rfl, by linarith⟩).le, hleft.le⟩)
  simp only at hφ
  refine ⟨φ, fun θ hθ => ?_, hφ, ?_⟩
  · rcases le_or_gt θ (lo + Real.pi) with h | h
    · rw [← hφ]
      exact hanti.antitoneOn hφI ⟨hφI.1.trans hθ.1, h⟩ hθ.1
    rcases le_or_gt θ (lo + 2 * Real.pi) with h' | h'
    · exact (hmid θ ⟨h.le, h'⟩).le
    · have e := hodd (θ - 2 * Real.pi)
      rw [sub_add_cancel] at e
      rw [e, Complex.neg_re, neg_nonpos, ← hφ]
      exact hanti.antitoneOn ⟨by linarith, by linarith [hθ.2, hφI.2]⟩ hφI (by linarith [hθ.2])
  · have h1 := abs_le.1 (hre φ).2.1
    have h2 := mul_lt_mul_of_pos_left (hsin φ hφI) hrA
    linarith [h1.1, mul_lt_mul_of_pos_left hA hr]

/-- **A simple branch point** of the zero set. -/
theorem branchAt_zeroSet {G : ℂ × ℂ → ℂ} (hG : ContDiff ℂ ∞ G) {x : ℂ × ℂ} (hx : G x = 0)
    (h2 : fderiv ℂ G x (0, 1) = 0) (h1 : fderiv ℂ G x (1, 0) ≠ 0)
    (h22 : fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0) :
    BranchAt {y | G y = 0} x := by
  obtain ⟨g, hg, hg0, hg1, hg2, hiff⟩ := exists_graph hG hx h2 h1 h22
  have hgd : deriv (fun z => g z - x.1) = deriv g := funext fun z => deriv_sub_const (f := g) x.1
  obtain ⟨ψ, hψ, hψ0, hψ1, hsq⟩ := exists_eq_sq (f := fun z => g z - x.1) (c := x.2)
    (hg.sub analyticAt_const) (by simp [hg0]) (by rw [hgd, hg1]) (by rwa [hgd])
  set χ := hψ.hasStrictDerivAt.localInverse _ _ _ hψ1
  have hχ : AnalyticAt ℂ χ 0 := hψ0 ▸ hψ.analyticAt_localInverse hψ1
  have hleft : ∀ᶠ z in 𝓝 x.2, χ (ψ z) = z :=
    hψ.hasStrictDerivAt.eventually_left_inverse hψ1
  have hright : ∀ᶠ u in 𝓝 (0 : ℂ), ψ (χ u) = u :=
    hψ0 ▸ hψ.hasStrictDerivAt.eventually_right_inverse hψ1
  have hχ0 : χ 0 = x.2 := hψ0 ▸ hleft.self_of_nhds
  set δ : ℂ → ℂ := fun u => χ u - χ (-u)
  have hδ : AnalyticAt ℂ δ 0 := hχ.sub ((neg_zero (G := ℂ)).symm ▸ hχ |>.comp analyticAt_id.neg)
  set a := deriv δ 0
  have ha : a ≠ 0 := by
    have h := (hψ.hasStrictDerivAt.to_localInverse hψ1).hasDerivAt
    rw [hψ0] at h
    have h' : HasDerivAt (fun u => χ (-u)) (-(deriv ψ x.2)⁻¹) 0 := by
      have h0 : HasDerivAt χ (deriv ψ x.2)⁻¹ (-(0 : ℂ)) := by rwa [neg_zero]
      exact (h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).congr_deriv (mul_neg_one _)
    rw [show a = _ from (h.sub h').deriv, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero (inv_ne_zero hψ1)
  set κ := ‖a‖ / 8 with hκdef
  have hκ : 0 < κ := div_pos (norm_pos_iff.2 ha) (by norm_num)
  have hlin : ∀ᶠ u in 𝓝 (0 : ℂ), ‖δ u - u * a‖ ≤ κ * ‖u‖ := by
    have h := hδ.differentiableAt.hasDerivAt.isLittleO.def hκ
    filter_upwards [h] with u hu
    simpa [δ] using hu
  have hlin' : ∀ᶠ u in 𝓝 (0 : ℂ), ‖deriv δ u - a‖ ≤ κ ∧ DifferentiableAt ℂ δ u := by
    filter_upwards [hδ.deriv.continuousAt.eventually (Metric.closedBall_mem_nhds a hκ),
      hδ.eventually_analyticAt] with u hu hu'
    exact ⟨by simpa [dist_eq_norm] using hu, hu'.differentiableAt⟩
  obtain ⟨U, hU, M, hM, hUM⟩ := mem_nhds_prod_iff.1 (hiff)
  have hψc : Tendsto ψ (𝓝 x.2) (𝓝 0) := hψ0 ▸ hψ.continuousAt.tendsto
  set M' := M ∩ {z | χ (ψ z) = z} ∩ {z | g z - x.1 = ψ z ^ 2}
  have hM' : M' ∈ 𝓝 x.2 := inter_mem (inter_mem hM hleft) hsq
  refine ⟨U ×ˢ M', prod_mem_nhds hU hM', fun p hp hpN => ?_, fun ε hε => ?_⟩
  · obtain ⟨hw, ⟨hpM, hpl⟩, hps⟩ := hpN
    have h0 : g p = x.1 := (hUM (Set.mk_mem_prod hw hpM)).1 hp
    have hψp : ψ p = 0 := by
      have e : g p - x.1 = ψ p ^ 2 := hps
      rw [h0, sub_self, eq_comm] at e
      exact pow_eq_zero_iff two_ne_zero |>.1 e
    have hpl' : χ (ψ p) = p := hpl
    show p = x.2
    rw [← hpl', hψp, hχ0]
  have hχt : Tendsto χ (𝓝 0) (𝓝 x.2) := hχ0 ▸ hχ.continuousAt.tendsto
  obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.1 (hlin.and (hlin'.and (hright.and
    ((hχt.eventually hM').and ((hχt.eventually (Metric.ball_mem_nhds _ hε)).and
      hχ.eventually_analyticAt)))))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  set r := min (η / 2) (min (Real.sqrt ε / 2) (Real.sqrt r₀ / 2))
  have hr : 0 < r := lt_min (half_pos hη) (lt_min (by positivity) (by positivity))
  have hrε : r ^ 2 < ε := by
    have h := pow_le_pow_left₀ hr.le ((min_le_right _ _).trans (min_le_left _ _)) 2
    rw [div_pow, Real.sq_sqrt hε.le] at h
    linarith
  have hrU : r ^ 2 < r₀ := by
    have h := pow_le_pow_left₀ hr.le ((min_le_right _ _).trans (min_le_right _ _)) 2
    rw [div_pow, Real.sq_sqrt hr₀.le] at h
    linarith
  set u : ℝ → ℂ := fun θ => r * Complex.exp ((θ / 2 : ℝ) * Complex.I)
  have hun : ∀ θ, ‖u θ‖ = r := fun θ => by
    simp [u, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr, -Complex.ofReal_div]
  have hsmall : ∀ v, ‖v‖ = r → _ := fun v hv => hηall (y := v)
    (by rw [dist_zero_right, hv]; linarith [min_le_left (η / 2) (min (Real.sqrt ε / 2) (Real.sqrt r₀ / 2))])
  have husq : ∀ θ, u θ ^ 2 = (r ^ 2 : ℝ) * Complex.exp (θ * Complex.I) := fun θ => by
    simp only [u, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hu2 : ∀ θ, u (θ + 2 * Real.pi) = -u θ := fun θ => by
    simp only [u]
    rw [show (((θ + 2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
      ((θ / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have hu : ∀ θ, HasDerivAt u (Complex.I / 2 * u θ) θ := fun θ => by
    have h := ((((hasDerivAt_id θ).div_const 2).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
    refine h.congr_deriv ?_
    simp only [u]
    push_cast
    simp
    ring
  have hfib : ∀ (θ : ℝ) (p : ℂ), ((x.1 + (r ^ 2 : ℝ) * Complex.exp (θ * Complex.I), p) ∈ {y | G y = 0} ∧
      (x.1 + (r ^ 2 : ℝ) * Complex.exp (θ * Complex.I), p) ∈ U ×ˢ M') ↔
        p = χ (u θ) ∨ p = χ (u (θ + 2 * Real.pi)) := by
    intro θ p
    rw [← husq]
    have hw : x.1 + u θ ^ 2 ∈ U := hball (by
      rw [Metric.mem_ball, dist_self_add_left, norm_pow, hun]
      exact hrU)
    constructor
    · rintro ⟨hp, -, ⟨hpM, hpl⟩, hps⟩
      have h0 : g p = x.1 + u θ ^ 2 := (hUM (Set.mk_mem_prod hw hpM)).1 hp
      have e : g p - x.1 = ψ p ^ 2 := hps
      rw [h0, add_sub_cancel_left, eq_comm, sq_eq_sq_iff_eq_or_eq_neg] at e
      rw [hu2]
      exact e.imp (fun e => by rw [← e, hpl]) fun e => by rw [← e, hpl]
    · intro hp
      obtain ⟨v, hv, hv2, rfl⟩ : ∃ v, ‖v‖ = r ∧ v ^ 2 = u θ ^ 2 ∧ p = χ v := by
        rcases hp with rfl | rfl
        · exact ⟨_, hun θ, rfl, rfl⟩
        · exact ⟨_, hun _, by rw [hu2, neg_sq], rfl⟩
      obtain ⟨-, -, hvr, hvM, -, -⟩ := hsmall v hv
      refine ⟨(hUM (Set.mk_mem_prod hw hvM.1.1)).2 ?_, hw, hvM⟩
      have e : g (χ v) - x.1 = ψ (χ v) ^ 2 := hvM.2
      rw [hvr, hv2] at e
      linear_combination e
  refine ⟨r ^ 2, ⟨pow_pos hr 2, hrε⟩, ?_⟩
  set D : ℝ → ℂ := fun θ => δ (u θ)
  have hDd : ∀ θ, HasDerivAt D (deriv δ (u θ) * (Complex.I / 2 * u θ)) θ := fun θ =>
    (hsmall _ (hun θ)).2.1.2.hasDerivAt.comp θ (hu θ)
  have hDodd : ∀ θ, D (θ + 2 * Real.pi) = -D θ := fun θ => by simp [D, δ, hu2]
  have hau : ∀ θ : ℝ, u θ * a = (r * ‖a‖ : ℝ) *
      Complex.exp (((θ / 2 + Complex.arg a : ℝ) : ℂ) * Complex.I) := fun θ => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    simp only [u]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  obtain ⟨φ, hφ, hφ0, hφim⟩ := exists_turn (A := ‖a‖) (κ := κ) (α := Complex.arg a) hDd
    hDodd hr
    (by rw [hκdef]; linarith [norm_pos_iff.2 ha])
    (fun θ => by rw [← hau]; simpa only [hun] using (hsmall _ (hun θ)).1)
    fun θ => by
      rw [← hau, show deriv δ (u θ) * (Complex.I / 2 * u θ) - Complex.I / 2 * (u θ * a) =
        (deriv δ (u θ) - a) * (Complex.I / 2 * u θ) by ring, norm_mul, norm_mul, hun, norm_div,
        Complex.norm_I, Complex.norm_two]
      refine (mul_le_mul_of_nonneg_right (hsmall _ (hun θ)).2.1.1 (by positivity)).trans ?_
      linarith [mul_pos hκ hr]
  refine ⟨φ, fun θ => χ (u θ), ?_, fun θ => ?_, fun θ => ⟨fun he => ?_, ?_, hfib θ⟩, fun θ hθ => ?_,
    ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun θ => ?_
    exact (hsmall _ (hun θ)).2.2.2.2.2.continuousAt.comp (hu θ).continuousAt
  · show χ (u (θ + 4 * Real.pi)) = χ (u θ)
    rw [show θ + 4 * Real.pi = θ + 2 * Real.pi + 2 * Real.pi by ring, hu2, hu2, neg_neg]
  · have h1 := congrArg ψ he
    simp only at h1
    rw [(hsmall _ (hun θ)).2.2.1, (hsmall _ (hun _)).2.2.1, hu2] at h1
    have h0 : u θ = 0 := by linear_combination h1 / 2
    have := hun θ
    rw [h0, norm_zero] at this
    linarith
  · exact (hsmall _ (hun θ)).2.2.2.2.1
  all_goals simp only [hu2]
  · exact hφ θ hθ
  · exact hφ0
  · exact hφim

end Knot.Filling
