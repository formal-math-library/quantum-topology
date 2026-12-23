/-
The extension of Ahlfors and Weill across the unit circle.
-/
import Canon.Lemmas.Kleinian.Schwarzian.Calculus
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Extension of solutions across the unit circle

Let `η` solve `η'' + (p / 2) η = 0` near the closed unit disc.  Outside put
`η (ζ) + (z - ζ) η' (ζ)` with `ζ = 1 / conj z`.  The extended function is continuously
differentiable, and for two solutions with Wronskian `1` the extensions `N`, `D` satisfy
`D ∂N - N ∂D = 1` everywhere and `D ∂̄N - N ∂̄D = ν`, where `ν` is zero on the disc and has
length `(1 - |ζ|²)² |p ζ| / 2` outside.  So `N / D` is a map with Beltrami coefficient `ν` and
Schwarzian derivative `p` on the disc.

## Main definitions

* `Kleinian.Schwarzian.outer`: the extension in the coordinate `w = 1 / z`.
* `Kleinian.Schwarzian.extend`: the extension in the coordinate `z`.
* `Kleinian.Schwarzian.discCoefficient`: the Beltrami coefficient `ν`.

## Main results

* `Kleinian.Schwarzian.IsSolutionPair.contDiff_extend`
* `Kleinian.Schwarzian.IsSolutionPair.cross`, `Kleinian.Schwarzian.IsSolutionPair.cross_outer`
* `Kleinian.Schwarzian.norm_discCoefficient_le`
-/

open Complex Filter Metric Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.Schwarzian

/-- The Ahlfors–Weill extension in the coordinate at infinity. -/
def outer (η : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * η (conj w) + (1 - w * conj w) * deriv η (conj w)

/-- The Ahlfors–Weill extension of a function from the closed disc to the plane. -/
def extend (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then η z else z * outer η z⁻¹

/-- The Beltrami coefficient in the coordinate at infinity. -/
def outerCoefficient (p : ℂ → ℂ) (w : ℂ) : ℂ :=
  -((1 - w * conj w) ^ 2 * p (conj w) / 2)

/-- The Beltrami coefficient: zero on the closed disc, the transported one outside. -/
def discCoefficient (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then 0 else (z / conj z) ^ 2 * outerCoefficient p z⁻¹

/-- Two solutions of `η'' + (p / 2) η = 0` on a disc larger than the unit disc, with the initial
values of `z` and `1`. -/
structure IsSolutionPair (p η₁ η₂ : ℂ → ℂ) (R : ℝ) : Prop where
  one_lt : 1 < R
  differentiableOn_fst : DifferentiableOn ℂ η₁ (ball 0 R)
  differentiableOn_snd : DifferentiableOn ℂ η₂ (ball 0 R)
  equation : ∀ z ∈ ball (0 : ℂ) R,
    deriv (deriv η₁) z = -(p z / 2) * η₁ z ∧ deriv (deriv η₂) z = -(p z / 2) * η₂ z
  initial : η₁ 0 = 0 ∧ deriv η₁ 0 = 1 ∧ η₂ 0 = 1 ∧ deriv η₂ 0 = 0

variable {p η η₁ η₂ : ℂ → ℂ} {R k : ℝ} {z w : ℂ}

/-- The coefficient has length at most `k` when `(1 - |z|²)² |p z| ≤ 2 k` in the disc. -/
theorem norm_discCoefficient_le (hk : 0 ≤ k)
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖p z‖ ≤ 2 * k) (z : ℂ) :
    ‖discCoefficient p z‖ ≤ k := by
  unfold discCoefficient
  split_ifs with h
  · simpa using hk
  · push Not at h
    have hz : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans h)
    have hw : ‖conj z⁻¹‖ < 1 := by
      rw [norm_conj, norm_inv]
      exact inv_lt_one_of_one_lt₀ h
    have h2 := hp _ hw
    have hc : ‖(1 : ℂ) - z⁻¹ * conj z⁻¹‖ = 1 - ‖conj z⁻¹‖ ^ 2 := by
      rw [mul_conj, ← ofReal_one, ← ofReal_sub, norm_real, normSq_eq_norm_sq, norm_conj,
        Real.norm_of_nonneg]
      rw [norm_conj] at hw
      nlinarith [norm_nonneg z⁻¹]
    rw [outerCoefficient, norm_mul, norm_pow, norm_div, norm_conj,
      div_self (norm_ne_zero_iff.2 hz), one_pow, one_mul, norm_neg, norm_div, norm_mul, norm_pow,
      hc, Complex.norm_ofNat]
    linarith

/-- The Wirtinger derivatives of the extension in the coordinate at infinity. -/
theorem wirtinger_outer (hη : AnalyticAt ℂ η (conj w)) :
    wirtinger (outer η) w = η (conj w) - conj w * deriv η (conj w) ∧
      wirtingerBar (outer η) w = (1 - w * conj w) * deriv (deriv η) (conj w) ∧
      ContDiffAt ℝ 1 (outer η) w := by
  have hc : HasFDerivAt (fun v : ℂ => conj v) (conjCLE : ℂ →L[ℝ] ℂ) w :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have h1 := (hη.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp w hc
  have h2 := (hη.deriv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp w hc
  have h : HasFDerivAt (outer η) _ w :=
    ((hasFDerivAt_id w).fun_mul h1).fun_add
      (((hasFDerivAt_const (1 : ℂ) w).fun_sub ((hasFDerivAt_id w).fun_mul hc)).fun_mul h2)
  have hC : ContDiffAt ℝ 1 (outer η) w := by
    have hcc : ContDiffAt ℝ 1 (fun v : ℂ => conj v) w := conjCLE.contDiff.contDiffAt
    exact (contDiffAt_id.mul ((hη.contDiffAt.restrict_scalars ℝ).comp w hcc)).add
      ((contDiffAt_const.sub (contDiffAt_id.mul hcc)).mul
        ((hη.deriv.contDiffAt.restrict_scalars ℝ).comp w hcc))
  refine and_assoc.1 ⟨eq_wirtinger_of_fderiv_apply fun v => ?_, hC⟩
  rw [h.fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    ContinuousLinearMap.id_apply, fderiv_eq_smul_deriv, smul_eq_mul,
    zero_apply, Function.comp_apply, id_eq]
  ring

/-- The Wirtinger derivatives of the extension outside the disc, in the coordinate `z`. -/
theorem wirtinger_mul_outer_inv (hη : AnalyticAt ℂ η (conj z⁻¹)) (hz : z ≠ 0) :
    wirtinger (fun u => u * outer η u⁻¹) z = deriv η (conj z⁻¹) ∧
      wirtingerBar (fun u => u * outer η u⁻¹) z =
        -(z / conj z ^ 2) * ((1 - z⁻¹ * conj z⁻¹) * deriv (deriv η) (conj z⁻¹)) ∧
      ContDiffAt ℝ 1 (fun u => u * outer η u⁻¹) z := by
  obtain ⟨ho1, ho2, hoC⟩ := wirtinger_outer hη
  have hdi : DifferentiableAt ℂ (fun u : ℂ => u⁻¹) z := differentiableAt_inv hz
  have hdo : DifferentiableAt ℝ (outer η) z⁻¹ := hoC.differentiableAt one_ne_zero
  obtain ⟨hi1, hi2⟩ := wirtinger_of_differentiableAt hdi
  obtain ⟨hc1, hc2⟩ := wirtinger_comp (g := fun u : ℂ => u⁻¹) hdo (hdi.restrictScalars ℝ)
  obtain ⟨hd1, hd2⟩ := wirtinger_of_differentiableAt (differentiableAt_id (𝕜 := ℂ) (x := z))
  obtain ⟨hm1, hm2⟩ := wirtinger_mul (f := id) (g := outer η ∘ fun u : ℂ => u⁻¹) (z := z)
    differentiableAt_id (hdo.comp z (hdi.restrictScalars ℝ))
  refine ⟨?_, ?_, contDiffAt_id.mul (hoC.comp z ((contDiffAt_inv ℂ hz).restrict_scalars ℝ))⟩
  · show wirtinger (fun u => id u * (outer η ∘ fun u : ℂ => u⁻¹) u) z = _
    rw [hm1, hc1, hd1, hi1, hi2, ho1, deriv_id, deriv_inv, Function.comp_apply, id, outer, map_zero]
    field_simp
    ring
  · show wirtingerBar (fun u => id u * (outer η ∘ fun u : ℂ => u⁻¹) u) z = _
    rw [hm2, hc2, hd2, hi1, hi2, ho2, deriv_inv]
    have : conj z ≠ 0 := (map_ne_zero _).2 hz
    simp only [id, map_neg, map_inv₀, map_pow]
    field_simp
    ring

namespace IsSolutionPair

variable (h : IsSolutionPair p η₁ η₂ R)
include h

/-- Both solutions are analytic on the disc. -/
theorem analyticAt (hz : z ∈ ball (0 : ℂ) R) : AnalyticAt ℂ η₁ z ∧ AnalyticAt ℂ η₂ z :=
  ⟨h.differentiableOn_fst.analyticAt (isOpen_ball.mem_nhds hz),
    h.differentiableOn_snd.analyticAt (isOpen_ball.mem_nhds hz)⟩

/-- The Wronskian is `1`. -/
theorem wronskian_eq_one (hz : z ∈ ball (0 : ℂ) R) : wronskian η₁ η₂ z = 1 := by
  have hd : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt (wronskian η₁ η₂) 0 w := fun w hw =>
    hasDerivAt_wronskian (h.analyticAt hw).1 (h.analyticAt hw).2 (h.equation w hw).1
      (h.equation w hw).2
  rw [isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (mem_ball_self (zero_lt_one.trans h.one_lt))]
  obtain ⟨h1, h2, h3, h4⟩ := h.initial
  simp [wronskian, h1, h2, h3, h4]

omit h in
/-- The point `conj w` lies in the disc when `w` does. -/
theorem conj_mem (hw : w ∈ ball (0 : ℂ) R) : conj w ∈ ball (0 : ℂ) R := by
  rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]

/-- **The cross products at infinity.** -/
theorem cross_outer (hw : w ∈ ball (0 : ℂ) R) :
    outer η₂ w * wirtinger (outer η₁) w - outer η₁ w * wirtinger (outer η₂) w = -1 ∧
      outer η₂ w * wirtingerBar (outer η₁) w - outer η₁ w * wirtingerBar (outer η₂) w =
        outerCoefficient p w * -1 := by
  obtain ⟨ha₁, ha₂⟩ := h.analyticAt (conj_mem hw)
  obtain ⟨he₁, he₂⟩ := h.equation _ (conj_mem hw)
  obtain ⟨o1, o2, -⟩ := wirtinger_outer ha₁
  obtain ⟨q1, q2, -⟩ := wirtinger_outer ha₂
  have hW := h.wronskian_eq_one (conj_mem hw)
  rw [wronskian] at hW
  rw [o1, o2, q1, q2, he₁, he₂, outerCoefficient, outer, outer]
  constructor
  · linear_combination -hW
  · linear_combination (1 - w * conj w) ^ 2 * (p (conj w) / 2) * hW

/-- Outside the disc the inverse lies in the disc. -/
theorem inv_mem (hz : R⁻¹ < ‖z‖) : z⁻¹ ∈ ball (0 : ℂ) R ∧ z ≠ 0 := by
  have hR : 0 < R := zero_lt_one.trans h.one_lt
  have h0 : 0 < ‖z‖ := (inv_pos.2 hR).trans hz
  exact ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hR hz, norm_pos_iff.1 h0⟩

/-- Near a point of the circle, in the two senses, the extension agrees with the solution and with
its outer form, which have the same derivative there. -/
theorem contDiff_extend_aux (hη : ∀ v ∈ ball (0 : ℂ) R, AnalyticAt ℂ η v) :
    ContDiff ℝ 1 (extend η) ∧
      ∀ z, (‖z‖ ≤ 1 → fderiv ℝ (extend η) z = fderiv ℝ η z) ∧
        (1 ≤ ‖z‖ → fderiv ℝ (extend η) z = fderiv ℝ (fun u => u * outer η u⁻¹) z) := by
  set g := fun u => u * outer η u⁻¹
  have hR := h.one_lt
  have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → ContDiffAt ℝ 1 η z := fun z hz =>
    (hη z (mem_ball_zero_iff.2 (hz.trans_lt hR))).contDiffAt.restrict_scalars ℝ
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → ContDiffAt ℝ 1 g z := fun z hz =>
    (wirtinger_mul_outer_inv (hη _ (conj_mem (h.inv_mem (hRi.trans_le hz)).1))
      (h.inv_mem (hRi.trans_le hz)).2).2.2
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → g z = η z ∧ fderiv ℝ g z = fderiv ℝ η z := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ zero_lt_one)
    have hzc : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
    have hcz : conj z⁻¹ = z := by rw [map_inv₀, inv_eq_of_mul_eq_one_left hzc]
    have hs : (1 : ℂ) - z⁻¹ * conj z⁻¹ = 0 := by rw [hcz, inv_mul_cancel₀ hz0, sub_self]
    have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.trans_lt hR)
    refine ⟨?_, ?_⟩
    · simp only [g, outer, hs]
      rw [zero_mul, add_zero, hcz, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    · obtain ⟨g1, g2, -⟩ := wirtinger_mul_outer_inv (η := η) (by rw [hcz]; exact hη z hzR) hz0
      obtain ⟨e1, e2⟩ := wirtinger_of_differentiableAt (hη z hzR).differentiableAt
      refine ContinuousLinearMap.ext fun v => ?_
      rw [fderiv_apply_eq g z v, fderiv_apply_eq η z v, g1, g2, e1, e2, hs, hcz]
      ring
  have hd : ∀ z, HasFDerivAt (extend η) (if ‖z‖ ≤ 1 then fderiv ℝ η z else fderiv ℝ g z) z := by
    intro z
    rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
    · rw [if_pos hz.le]
      refine ((hin z hz.le).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hz] with u hu
      exact if_pos (le_of_lt hu)
    · rw [if_pos hz.le]
      refine HasFDerivWithinAt.hasFDerivAt_of_univ
        (.mono (t := {u : ℂ | ‖u‖ ≤ 1} ∪ {u | 1 ≤ ‖u‖}) ?_ fun u _ => le_total ‖u‖ 1)
      refine (((hin z hz.le).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr
        (fun u hu => if_pos hu) (if_pos hz.le)).union ?_
      rw [← (hcirc z hz).2]
      refine ((hout z hz.ge).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr
        (fun u hu => ?_) ((if_pos hz.le).trans (hcirc z hz).1.symm)
      rcases eq_or_lt_of_le (show 1 ≤ ‖u‖ from hu) with hu | hu
      · exact (if_pos hu.ge).trans (hcirc u hu.symm).1.symm
      · exact if_neg hu.not_ge
    · rw [if_neg hz.not_ge]
      refine ((hout z hz.le).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Ioi).mem_nhds hz] with u hu
      exact if_neg (not_le.2 hu)
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun z => (hd z).differentiableAt, ?_⟩, fun z =>
    ⟨fun hz => by rw [(hd z).fderiv, if_pos hz], fun hz => ?_⟩⟩
  · rw [show fderiv ℝ (extend η) = fun z => if ‖z‖ ≤ 1 then fderiv ℝ η z else fderiv ℝ g z from
      funext fun z => (hd z).fderiv]
    refine continuous_if (fun z hz => ?_) ?_ ?_
    · exact (hcirc z (frontier_le_subset_eq continuous_norm continuous_const hz)).2.symm
    · rw [(isClosed_le continuous_norm continuous_const).closure_eq]
      exact fun z hz => ((hin z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
    · refine fun z hz => ((hout z ?_).continuousAt_fderiv one_ne_zero).continuousWithinAt
      exact closure_minimal (fun u hu => (not_le.1 hu).le)
        (isClosed_le continuous_const continuous_norm) hz
  · rcases eq_or_lt_of_le hz with hz | hz
    · rw [(hd z).fderiv, if_pos hz.ge, (hcirc z hz.symm).2]
    · rw [(hd z).fderiv, if_neg hz.not_ge]

/-- The extensions are continuously differentiable. -/
theorem contDiff_extend : ContDiff ℝ 1 (extend η₁) ∧ ContDiff ℝ 1 (extend η₂) :=
  ⟨(h.contDiff_extend_aux fun _ hv => (h.analyticAt hv).1).1,
    (h.contDiff_extend_aux fun _ hv => (h.analyticAt hv).2).1⟩

/-- **The cross products.** -/
theorem cross (z : ℂ) :
    extend η₂ z * wirtinger (extend η₁) z - extend η₁ z * wirtinger (extend η₂) z = 1 ∧
      extend η₂ z * wirtingerBar (extend η₁) z - extend η₁ z * wirtingerBar (extend η₂) z =
        discCoefficient p z := by
  have d1 := (h.contDiff_extend_aux fun _ hv => (h.analyticAt hv).1).2 z
  have d2 := (h.contDiff_extend_aux fun _ hv => (h.analyticAt hv).2).2 z
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.trans_lt h.one_lt)
    obtain ⟨ha₁, ha₂⟩ := h.analyticAt hzR
    have e1 := wirtinger_of_differentiableAt ha₁.differentiableAt
    have e2 := wirtinger_of_differentiableAt ha₂.differentiableAt
    have hW := h.wronskian_eq_one hzR
    rw [wronskian] at hW
    simp only [wirtinger, wirtingerBar] at e1 e2 ⊢
    rw [d1.1 hz, d2.1 hz, e1.1, e1.2, e2.1, e2.2, extend, extend, if_pos hz, if_pos hz,
      discCoefficient, if_pos hz]
    exact ⟨hW, by ring⟩
  · obtain ⟨hw, hz0⟩ := h.inv_mem ((inv_lt_one_of_one_lt₀ h.one_lt).trans hz)
    obtain ⟨ha₁, ha₂⟩ := h.analyticAt (conj_mem hw)
    obtain ⟨he₁, he₂⟩ := h.equation _ (conj_mem hw)
    obtain ⟨a1, b1, -⟩ := wirtinger_mul_outer_inv ha₁ hz0
    obtain ⟨a2, b2, -⟩ := wirtinger_mul_outer_inv ha₂ hz0
    have hW := h.wronskian_eq_one (conj_mem hw)
    rw [wronskian] at hW
    simp only [wirtinger, wirtingerBar] at a1 a2 b1 b2 ⊢
    rw [d1.2 hz.le, d2.2 hz.le, a1, a2, b1, b2, extend, extend, if_neg hz.not_ge, if_neg hz.not_ge,
      discCoefficient, if_neg hz.not_ge, he₁, he₂, outerCoefficient, outer, outer]
    constructor
    · linear_combination z * z⁻¹ * hW + mul_inv_cancel₀ hz0
    · linear_combination -(z / conj z) ^ 2 * (1 - z⁻¹ * conj z⁻¹) ^ 2 *
        (p (conj z⁻¹) / 2) * hW

end IsSolutionPair

end Kleinian.Schwarzian
