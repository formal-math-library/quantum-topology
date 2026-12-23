/-
The critical points of the height of a spun annulus.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.SpunAnnulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Set.Card

/-!
# The height of a spun annulus

Let an arc be given as in `Knot.Annulus.SpinArc` and let `x s = Ξ (sin s) cos s` be its first
coordinate, so that `-x` is the distance from the plane `x = 0` about which it is turned.  The
height of the spun annulus is critical only on the meridian `θ = π / 2`, over the critical points
of `x` in the window.  It is there non-degenerate where `x` is, is never a minimum, and is a saddle
exactly over a local maximum of `x`, that is, over a point where the arc is nearest to the plane.
So the annulus turned upside down is a ribbon concordance with as many saddles as the arc has
such points.

## Main results

* `Knot.Annulus.SpinArc.exists_morseAnnulus`: the spun annulus with the kinds of its critical
  points.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot

namespace Annulus

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- The value of a differential on the two axes gives the derivatives of the two slices. -/
private theorem hasDerivAt_slices {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t => g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 ∧
      HasDerivAt (fun c => g (p.1, c)) (fderiv ℝ g p (0, 1)) p.2 :=
  ⟨hg.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)),
    hg.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))⟩

/-- The second derivative on two vectors is the derivative, along the first, of the differential
on the second. -/
private theorem deriv_fderiv_along {g : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) {γ : ℝ → ℝ × ℝ} {a : ℝ} (hγ : HasDerivAt γ v a) (hp : γ a = p)
    (w : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ g (γ s) w) (fderiv ℝ (fderiv ℝ g) p v w) a := by
  subst hp
  have h : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (γ a)) (γ a) :=
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt a (h.comp_hasDerivAt a hγ)

/-- A bilinear form that vanishes on the two pairs of different axes, in coordinates. -/
private theorem apply_diag (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (h12 : B (1, 0) (0, 1) = 0)
    (h21 : B (0, 1) (1, 0) = 0) (v w : ℝ × ℝ) :
    B v w = v.1 * w.1 * B (1, 0) (1, 0) + v.2 * w.2 * B (0, 1) (0, 1) := by
  have hv : ∀ u : ℝ × ℝ, u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) := fun u => by
    ext <;> simp
  conv_lhs => rw [hv v, hv w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h12, h21]
  ring

/-- The derivative of an arc function vanishes outside the open window. -/
theorem SpinArc.deriv_eq_zero (hA : SpinArc Ξ Y Z b₁ b₂ r₀) {B : ℝ}
    (hB : ¬(b₁ < B ∧ B < b₂)) : deriv Ξ B = 0 := by
  have hc : IsClosed {B | deriv Ξ B = 0} :=
    isClosed_eq (hA.smoothΞ.continuous_deriv (by simp)) continuous_const
  have key : ∀ U : Set ℝ, IsOpen U → (∀ B ∈ U, ¬(b₁ < B ∧ B < b₂)) →
      ∀ B ∈ closure U, deriv Ξ B = 0 := fun U hU hout B hB =>
    closure_minimal (fun B hB => by
      have h : Ξ =ᶠ[𝓝 B] fun _ => (1 : ℝ) := by
        filter_upwards [hU.mem_nhds hB] with B' hB'
        exact (hA.std B' (hout B' hB')).1
      show deriv Ξ B = 0
      rw [h.deriv_eq, deriv_const]) hc hB
  rcases le_or_gt B b₁ with h | h
  · exact key (Iio b₁) isOpen_Iio (fun B hB h' => lt_asymm h'.1 hB) B (by rwa [closure_Iio])
  · exact key (Ioi b₂) isOpen_Ioi (fun B hB h' => lt_asymm h'.2 hB) B
      (by rw [closure_Ioi]; exact not_lt.1 fun h' => hB ⟨h, h'⟩)

/-- The derivative of the first coordinate of the arc. -/
private theorem hasDerivAt_arcX (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (s : ℝ) :
    HasDerivAt (fun s => Ξ (Real.sin s) * Real.cos s)
      (deriv Ξ (Real.sin s) * Real.cos s * Real.cos s + Ξ (Real.sin s) * -Real.sin s) s :=
  ((hA.smoothΞ.differentiable (by simp) (Real.sin s)).hasDerivAt.comp s
    (Real.hasDerivAt_sin s)).mul (Real.hasDerivAt_cos s)

/-- The differential of the coordinate `B` on the two axes. -/
private theorem hasDerivAt_spinB_slices {p : ℝ × ℝ} (hp : |p.2| < 1) :
    HasDerivAt (fun t => spinB (t, p.2)) (Real.sqrt (1 - p.2 ^ 2) * Real.cos p.1) p.1 ∧
      HasDerivAt (fun c => spinB (p.1, c))
        (-p.2 / Real.sqrt (1 - p.2 ^ 2) * Real.sin p.1) p.2 := by
  refine ⟨?_, ?_⟩
  · show HasDerivAt (fun t => Real.sqrt (1 - p.2 ^ 2) * Real.sin t) _ _
    exact (Real.hasDerivAt_sin p.1).const_mul _
  have h := (((hasDerivAt_id p.2).pow 2).const_sub 1).sqrt (one_sub_sq_pos hp).ne'
  refine (h.mul_const (Real.sin p.1)).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]
  push_cast
  ring

/-- The height of the spun annulus as an exponential. -/
private theorem spinH_eq_exp (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (p : ℝ × ℝ) :
    spinH Ξ χ p = p.2 * Real.exp ((1 - χ p.2) * Real.log (Ξ (spinB p))) := by
  rw [spinH, spinE, sub_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (hA.pos _)]
  ring

/-- **Where the height of the spun annulus is critical**: on the meridian `θ = π / 2`, over the
window, above the cutoff. -/
theorem window_of_fderiv_spinH_eq_zero (hA : SpinArc Ξ Y Z b₁ b₂ r₀)
    (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {p : ℝ × ℝ} (h0 : 0 < p.2) (h1 : p.2 < 1)
    (hd : DifferentiableAt ℝ (spinH Ξ χ) p) (hcrit : fderiv ℝ (spinH Ξ χ) p = 0) :
    Real.cos p.1 = 0 ∧ Real.sin p.1 = 1 ∧ b₁ < Real.sqrt (1 - p.2 ^ 2) ∧
      Real.sqrt (1 - p.2 ^ 2) < b₂ ∧ c₁ < p.2 := by
  have hp : |p.2| < 1 := abs_lt.2 ⟨by linarith, h1⟩
  obtain ⟨hθ, hc⟩ := hasDerivAt_slices hd
  rw [hcrit] at hθ hc
  obtain ⟨hBθ, hBc⟩ := hasDerivAt_spinB_slices hp
  have hΞ := hA.pos (spinB p)
  have hL : HasDerivAt (fun B => Real.log (Ξ B)) (deriv Ξ (spinB p) / Ξ (spinB p)) (spinB p) :=
    (hA.smoothΞ.differentiable (by simp) _).hasDerivAt.log hΞ.ne'
  set e : ℝ := Real.exp ((1 - χ p.2) * Real.log (Ξ (spinB p))) with he
  have hepos : 0 < e := Real.exp_pos _
  have hθ' : p.2 * (e * ((1 - χ p.2) * (deriv Ξ (spinB p) / Ξ (spinB p) *
      (Real.sqrt (1 - p.2 ^ 2) * Real.cos p.1)))) = 0 := by
    have h := (((hL.comp p.1 hBθ).const_mul (1 - χ p.2)).exp).const_mul p.2
    refine h.unique (hθ.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact (spinH_eq_exp hA (t, p.2)).symm
  have hχ : HasDerivAt χ (deriv χ p.2) p.2 := (hC.smooth.differentiable (by simp) _).hasDerivAt
  have hc' : 1 * e + p.2 * (e * (-deriv χ p.2 * Real.log (Ξ (spinB p)) + (1 - χ p.2) *
      (deriv Ξ (spinB p) / Ξ (spinB p) *
        (-p.2 / Real.sqrt (1 - p.2 ^ 2) * Real.sin p.1)))) = 0 := by
    have h := (hasDerivAt_id p.2).mul ((hχ.const_sub 1).mul (hL.comp p.2 hBc)).exp
    refine h.unique (hc.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
    exact (spinH_eq_exp hA (p.1, c)).symm
  have hne : (1 - χ p.2) * (deriv Ξ (spinB p) / Ξ (spinB p)) ≠ 0 := by
    intro h
    have h2 : e * (1 - p.2 * deriv χ p.2 * Real.log (Ξ (spinB p))) = 0 := by
      linear_combination hc' - e * p.2 * (-p.2 / Real.sqrt (1 - p.2 ^ 2) * Real.sin p.1) * h
    have h3 : |p.2 * deriv χ p.2 * Real.log (Ξ (spinB p))| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hC.logBound _) (abs_nonneg _)).trans (hC.slow _)
    linarith [(mul_eq_zero.1 h2).resolve_left hepos.ne', (abs_le.1 h3).2]
  have hR : 0 < Real.sqrt (1 - p.2 ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hp)
  have hcos : Real.cos p.1 = 0 := by
    have h : p.2 * e * ((1 - χ p.2) * (deriv Ξ (spinB p) / Ξ (spinB p))) *
        Real.sqrt (1 - p.2 ^ 2) * Real.cos p.1 = 0 := by linear_combination hθ'
    exact (mul_eq_zero.1 h).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h0.ne' hepos.ne') hne) hR.ne')
  have hwin : b₁ < spinB p ∧ spinB p < b₂ := by
    by_contra h
    exact hne (by rw [hA.deriv_eq_zero h, zero_div, mul_zero])
  have hsin : Real.sin p.1 = 1 := by
    rcases sq_eq_one_iff.1 (by nlinarith [Real.sin_sq_add_cos_sq p.1] :
      Real.sin p.1 ^ 2 = 1) with h | h
    · exact h
    · exfalso
      have h2 := hwin.1
      rw [spinB, h] at h2
      linarith [hA.b₁_pos]
  have hB : spinB p = Real.sqrt (1 - p.2 ^ 2) := by rw [spinB, hsin, mul_one]
  rw [hB] at hwin
  refine ⟨hcos, hsin, hwin.1, hwin.2, ?_⟩
  have h2 : Real.sqrt (1 - p.2 ^ 2) ^ 2 = 1 - p.2 ^ 2 := Real.sq_sqrt (one_sub_sq_pos hp).le
  have h3 : (1 : ℝ) ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith [hC.M_nonneg])
  have h4 : c₁ ^ 2 ≤ c₁ ^ 2 * Real.exp (2 * M) := le_mul_of_one_le_right (sq_nonneg _) h3
  have h5 : Real.sqrt (1 - p.2 ^ 2) ^ 2 < b₂ ^ 2 :=
    pow_lt_pow_left₀ hwin.2 hR.le two_ne_zero
  exact lt_of_pow_lt_pow_left₀ 2 h0.le (by linarith [hC.c₁_small])

/-- **The kind of a critical point of the height of the spun annulus.**  Over a critical point `s`
of the first coordinate of the arc the second derivative is diagonal, negative along the
latitude, and along the meridian minus a positive multiple of that of the coordinate. -/
theorem hessian_spinH (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {p : ℝ × ℝ}
    (h0 : 0 < p.2) (h1 : p.2 < 1) (hd : ContDiffAt ℝ ∞ (spinH Ξ χ) p)
    (hcrit : fderiv ℝ (spinH Ξ χ) p = 0) :
    let x : ℝ → ℝ := fun s => Ξ (Real.sin s) * Real.cos s
    let s : ℝ := Real.arccos (-p.2)
    deriv x s = 0 ∧ ∃ a k : ℝ, a < 0 ∧ 0 < k ∧ ∀ v w : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ (spinH Ξ χ)) p v w =
        v.1 * w.1 * a + v.2 * w.2 * (-(k * deriv (deriv x) s)) := by
  intro x s
  obtain ⟨hcos, hsin, hw₁, hw₂, hc₁⟩ :=
    window_of_fderiv_spinH_eq_zero hA hC h0 h1 (hd.differentiableAt (by simp)) hcrit
  have hp : |p.2| < 1 := abs_lt.2 ⟨by linarith, h1⟩
  have hU : ∀ᶠ q in 𝓝 p, c₁ < q.2 ∧ q.2 < 1 :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hc₁, h1⟩
  have hform : ∀ q : ℝ × ℝ, c₁ < q.2 →
      spinH Ξ χ q = q.2 * Ξ (Real.sqrt (1 - q.2 ^ 2) * Real.sin q.1) := fun q hq => by
    have hq' : c₁ ≤ |q.2| := hq.le.trans (le_abs_self _)
    rw [spinH, spinE_eq_one_of_le hC hq', mul_one, mul_comm]
    rfl
  have hsd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (spinH Ξ χ) q := by
    filter_upwards [(hd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with q hq
    exact hq.differentiableAt one_ne_zero
  -- the latitude derivative near the point
  have hg₁ : ∀ᶠ q in 𝓝 p, fderiv ℝ (spinH Ξ χ) q (1, 0) =
      q.2 * (deriv Ξ (spinB q) * (Real.sqrt (1 - q.2 ^ 2) * Real.cos q.1)) := by
    filter_upwards [hU, hsd] with q hq hqd
    have hq' : |q.2| < 1 := abs_lt.2 ⟨by linarith [hC.c₀_pos, hC.c₀_lt], hq.2⟩
    have h := ((hA.smoothΞ.differentiable (by simp) (spinB q)).hasDerivAt.comp q.1
      (hasDerivAt_spinB_slices hq').1).const_mul q.2
    exact ((hasDerivAt_slices hqd).1.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hform (t, q.2) hq.1).symm)).unique h
  set R : ℝ := Real.sqrt (1 - p.2 ^ 2) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (one_sub_sq_pos hp)
  have hB : spinB p = R := by rw [spinB, hsin, mul_one]
  have hcurve₁ : HasDerivAt (fun t => ((t, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hcurve₂ : HasDerivAt (fun c => ((p.1, c) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hev₁ : ∀ᶠ t in 𝓝 p.1, fderiv ℝ (spinH Ξ χ) (t, p.2) (1, 0) =
      p.2 * (deriv Ξ (spinB (t, p.2)) * (R * Real.cos t)) :=
    hcurve₁.continuousAt.eventually hg₁
  have h11 : fderiv ℝ (fderiv ℝ (spinH Ξ χ)) p (1, 0) (1, 0) =
      -(p.2 * deriv Ξ R * R) := by
    have hd' : HasDerivAt (deriv Ξ) (deriv (deriv Ξ) (spinB p)) (spinB p) :=
      ((hA.smoothΞ.iterate_deriv 1).differentiable (by simp) _).hasDerivAt
    have h := ((hd'.comp p.1 (hasDerivAt_spinB_slices hp).1).mul
      ((Real.hasDerivAt_cos p.1).const_mul R)).const_mul p.2
    rw [((deriv_fderiv_along hd hcurve₁ rfl (1, 0)).congr_of_eventuallyEq
      (hev₁.mono fun t ht => ht.symm)).unique h]
    simp only [Function.comp_apply, hcos, hsin, show spinB (p.1, p.2) = R from hB]
    ring
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ (spinH Ξ χ)) p v w =
      fderiv ℝ (fderiv ℝ (spinH Ξ χ)) p w v := fun v w =>
    (hd.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  have h21 : fderiv ℝ (fderiv ℝ (spinH Ξ χ)) p (0, 1) (1, 0) = 0 := by
    refine ((deriv_fderiv_along hd hcurve₂ rfl (1, 0)).congr_of_eventuallyEq ?_).unique
      (hasDerivAt_const p.2 (0 : ℝ))
    filter_upwards [hcurve₂.continuousAt.eventually hg₁] with c hc
    rw [hc, hcos]
    ring
  -- along the meridian
  set σ : ℝ → ℝ := fun c => Real.arccos (-c) with hσ
  have hσd : HasDerivAt σ (1 / Real.sqrt (1 - p.2 ^ 2)) p.2 := by
    refine ((Real.hasDerivAt_arccos (x := -p.2) (by linarith) (by linarith)).comp p.2
      (hasDerivAt_neg p.2)).congr_deriv ?_
    rw [neg_sq]
    ring
  have hmer : ∀ᶠ c in 𝓝 p.2, spinH Ξ χ (p.1, c) = -(x (σ c)) := by
    filter_upwards [hcurve₂.continuousAt.eventually hU] with c hc
    have hpos : 0 < c := by linarith [hc.1, hC.c₀_pos, hC.c₀_lt]
    have hc2 : c < 1 := hc.2
    rw [hform _ hc.1]
    simp only [x, hσ, Real.sin_arccos, neg_sq, hsin, mul_one,
      Real.cos_arccos (show -1 ≤ -c by linarith) (by linarith)]
    ring
  have hxs : ContDiff ℝ ∞ x := (hA.smoothΞ.comp Real.contDiff_sin).mul Real.contDiff_cos
  have hσ2 : ContDiffAt ℝ 2 σ p.2 :=
    (Real.contDiffAt_arccos (x := -p.2) (by linarith) (by linarith)).comp p.2 contDiffAt_id.neg
  have hx0 : deriv x s = 0 := by
    have h := (hasDerivAt_slices (hd.differentiableAt (by simp))).2
    rw [hcrit] at h
    have h2 := (((hxs.differentiable (by simp) s).hasDerivAt.comp p.2 hσd).neg).unique
      (h.congr_of_eventuallyEq (hmer.mono fun c hc => by simpa using hc.symm))
    have h3 : deriv x s * (1 / Real.sqrt (1 - p.2 ^ 2)) = 0 := neg_eq_zero.1 h2
    exact (mul_eq_zero.1 h3).resolve_right (one_div_ne_zero hRpos.ne')
  refine ⟨hx0, -(p.2 * deriv Ξ R * R), (1 / R) ^ 2, ?_, by positivity, fun v w => ?_⟩
  · have h := hx0
    rw [(hasDerivAt_arcX hA s).deriv, show Real.sin s = R by
      simp only [s, Real.sin_arccos, neg_sq, hR], show Real.cos s = -p.2 from
      Real.cos_arccos (by linarith) (by linarith)] at h
    have hΞ' : 0 < deriv Ξ R := by
      have hpos : 0 < Ξ R * R := mul_pos (hA.pos R) hRpos
      by_contra hle
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) (sq_nonneg p.2)]
    linarith [mul_pos (mul_pos h0 hΞ') hRpos]
  · rw [apply_diag _ (by rw [hsym, h21]) h21 v w, h11]
    congr 2
    have hev₂ : ∀ᶠ c in 𝓝 p.2, fderiv ℝ (spinH Ξ χ) (p.1, c) (0, 1) =
        deriv (fun c => -(x (σ c))) c := by
      filter_upwards [hcurve₂.continuousAt.eventually hsd, hmer.eventually_nhds] with c hc hc'
      rw [← (hasDerivAt_slices hc).2.deriv]
      exact EventuallyEq.deriv_eq hc'
    have hxσ : ContDiffAt ℝ 2 (x ∘ σ) p.2 :=
      (hxs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp p.2 hσ2
    have h2 : HasDerivAt (deriv fun c => -(x (σ c)))
        (-(fderiv ℝ (fderiv ℝ (x ∘ σ)) p.2 1 1)) p.2 := by
      have hd2 : DifferentiableAt ℝ (fun c => fderiv ℝ (x ∘ σ) c 1) p.2 :=
        ((hxσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const _)
      have h3 := hd2.hasDerivAt.neg
      rw [SecondDerivative.fderiv_fderiv_real, one_mul, one_mul]
      rw [show deriv (x ∘ σ) = fun c => fderiv ℝ (x ∘ σ) c 1 from
        funext fun c => fderiv_apply_one_eq_deriv.symm]
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun c => deriv.neg)
    rw [((deriv_fderiv_along hd hcurve₂ rfl (0, 1)).congr_of_eventuallyEq
      (hev₂.mono fun c hc => hc.symm)).unique h2,
      SecondDerivative.fderiv_fderiv_comp hσ2 (hxs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (by ext; simpa using hx0),
      fderiv_apply_one_eq_deriv, hσd.deriv, SecondDerivative.fderiv_fderiv_real]
    simp only [hσ, hR, s]
    ring

/-- **The spun annulus with the kinds of its critical points.**  If the first coordinate `x` of
the arc is non-degenerate at its critical points in the window and has at most `n` local maxima
there, the height of the spun annulus has only non-degenerate critical points, no minimum and at
most `n` saddles in a period. -/
theorem SpinArc.exists_morseAnnulus (hA : SpinArc Ξ Y Z b₁ b₂ r₀)
    (hnd : ∀ s ∈ Ioo (Real.pi / 2) Real.pi, b₁ < Real.sin s → Real.sin s < b₂ →
      deriv (fun s => Ξ (Real.sin s) * Real.cos s) s = 0 →
        deriv (deriv fun s => Ξ (Real.sin s) * Real.cos s) s ≠ 0)
    {n : ℕ} (hn : {s | s ∈ Ioo (Real.pi / 2) Real.pi ∧ b₁ < Real.sin s ∧ Real.sin s < b₂ ∧
      deriv (fun s => Ξ (Real.sin s) * Real.cos s) s = 0 ∧
        deriv (deriv fun s => Ξ (Real.sin s) * Real.cos s) s < 0}.encard ≤ n) :
    ∃ (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ F ∧
      (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) =
        (!₂[Ξ (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)], u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (!₂[r * Real.cos t, r * Real.sin t, 0], u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ p, Function.Injective (fderiv ℝ F p)) ∧
      (∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p) ∧
          ¬ IsMinAt (fun q => (F q).2) p) ∧
      {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * Real.pi) ∧ IsSaddleAt (fun q => (F q).2) p}.encard ≤ n := by
  obtain ⟨F, r, hr, hF, hper, h0, h1, hh, hinj, hfd, χ, c₀, c₁, M, hC, hloc⟩ := hA.exists_annulus
  have hcritical : ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
      Real.cos p.1 = 0 ∧ Real.sin p.1 = 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      Real.arccos (-p.2) ∈ Ioo (Real.pi / 2) Real.pi ∧
      b₁ < Real.sin (Real.arccos (-p.2)) ∧ Real.sin (Real.arccos (-p.2)) < b₂ ∧
      deriv (fun s => Ξ (Real.sin s) * Real.cos s) (Real.arccos (-p.2)) = 0 ∧
      ∃ a k : ℝ, a < 0 ∧ 0 < k ∧ ∀ v w : ℝ × ℝ,
        fderiv ℝ (fderiv ℝ fun q => (F q).2) p v w = v.1 * w.1 * a + v.2 * w.2 *
          (-(k * deriv (deriv fun s => Ξ (Real.sin s) * Real.cos s) (Real.arccos (-p.2)))) := by
    intro p hp
    rcases hloc p with h | ⟨hc0, hc1, h⟩
    · exfalso
      rw [EventuallyEq.fderiv_eq (show (fun q => (F q).2) =ᶠ[𝓝 p] Prod.snd from h),
        fderiv_snd] at hp
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hp
    · have he : (fun q => (F q).2) =ᶠ[𝓝 p] spinH Ξ χ :=
        h.mono fun q hq => congrArg Prod.snd hq
      rw [he.fderiv_eq] at hp
      have hd : ContDiffAt ℝ ∞ (spinH Ξ χ) p :=
        ((contDiff_snd.comp hF).contDiffAt).congr_of_eventuallyEq he.symm
      obtain ⟨hcos, hsin, hw₁, hw₂, -⟩ :=
        window_of_fderiv_spinH_eq_zero hA hC hc0 hc1 (hd.differentiableAt (by simp)) hp
      obtain ⟨hx, a, k, ha, hk, hB⟩ := hessian_spinH hA hC hc0 hc1 hd hp
      refine ⟨hcos, hsin, hc0, hc1, ⟨?_, ?_⟩, ?_, ?_, hx, a, k, ha, hk, fun v w => ?_⟩
      · rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
      · exact (Real.arccos_le_pi _).lt_of_ne fun he => by
          linarith [Real.arccos_eq_pi.1 he]
      · simpa [Real.sin_arccos] using hw₁
      · simpa [Real.sin_arccos] using hw₂
      · rw [he.fderiv.fderiv_eq, hB]
  refine ⟨F, r, hr, hF, hper, h0, h1, hh, hinj, hfd, fun p hp => ?_, ?_⟩
  · obtain ⟨-, -, -, -, hs, hw₁, hw₂, hx, a, k, ha, hk, hB⟩ := hcritical p hp
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun hmin => ?_⟩
    · have hzero : ∀ w : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun q => (F q).2) p v w = 0 := fun w => by
        rw [hv]; rfl
      have h2 := hnd _ hs hw₁ hw₂ hx
      have e1 := hzero (1, 0)
      have e2 := hzero (0, 1)
      rw [hB] at e1 e2
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add] at e1 e2
      exact Prod.ext ((mul_eq_zero.1 e1).resolve_right ha.ne)
        ((mul_eq_zero.1 e2).resolve_right (neg_ne_zero.2 (mul_ne_zero hk.ne' h2)))
    · have h2 := hmin.2 (1, 0) (by simp)
      rw [hB] at h2
      simp only [mul_one, mul_zero, zero_mul, add_zero, one_mul] at h2
      linarith
  · refine le_trans ?_ hn
    refine Set.encard_le_encard_of_injOn (f := fun p => Real.arccos (-p.2)) ?_ ?_
    · rintro p ⟨-, hp⟩
      obtain ⟨-, -, -, -, hs, hw₁, hw₂, hx, a, k, ha, hk, hB⟩ := hcritical p hp.1
      refine ⟨hs, hw₁, hw₂, hx, ?_⟩
      obtain ⟨w, hw⟩ := hp.2.2
      rw [hB] at hw
      by_contra hle
      nlinarith [mul_nonneg (mul_nonneg hk.le (not_lt.1 hle)) (mul_self_nonneg w.2),
        mul_nonneg (neg_nonneg.2 ha.le) (mul_self_nonneg w.1)]
    · rintro p ⟨hpI, hp⟩ q ⟨hqI, hq⟩ he
      obtain ⟨hcp, hsp, hp0, hp1, -⟩ := hcritical p hp.1
      obtain ⟨hcq, hsq, hq0, hq1, -⟩ := hcritical q hq.1
      refine Prod.ext ?_ (neg_injective (Real.arccos_injOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ he))
      obtain ⟨m, hm⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (hcp.trans hcq.symm)
        (hsp.trans hsq.symm)
      have h2 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
        constructor <;> nlinarith [Real.pi_pos, hpI.1, hpI.2, hqI.1, hqI.2]
      have h3 : m = 0 := by
        have h4 : (-1 : ℤ) < m := by exact_mod_cast h2.1
        have h5 : m < (1 : ℤ) := by exact_mod_cast h2.2
        omega
      rw [h3] at hm
      simp only [Int.cast_zero, zero_mul] at hm
      linarith

end Annulus

end Knot
