/-
Two isotopies on the two sides of the unit sphere made into one by a flat conjugation.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.FloerLinks.Ball.FlatProfile
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Isotopies with a corner along the sphere

Two supported families which fix the unit sphere, one used inside and one outside, form a family
of homeomorphisms with a corner along the sphere.  Conjugation by the radial map of a flat profile
makes it smooth, and keeps every set which is a cone near the sphere.  This is how two
straightenings of a composite of cobordisms between balls are joined by an isotopy.

## Main results

* `FloerLinks.LinkedBall.Flatten.exists_flatConj`: the local form at the sphere.
* `FloerLinks.LinkedBall.exists_flattened`: the smoothed family.
-/

open Set Filter Function Metric
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.LinkedBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Flatten

/-- The signed squared distance to the sphere of the image of the point at signed height `σ` on
the ray of `x`, in the parameters `(t, x, σ)`. -/
def sideHeight (f : ℝ → E → E) (s : ℝ) (q : ℝ × E × ℝ) : ℝ :=
  s * (‖f q.1 ((1 + s * q.2.2) • q.2.1)‖ ^ 2 - 1)

/-- The mean derivative of `sideHeight` in the height: its quotient by the height. -/
def heightQuotient (f : ℝ → E → E) (s : ℝ) (q : ℝ × E × ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ (sideHeight f s) (q.1, q.2.1, τ * q.2.2) (0, 0, 1)

/-- The signed squared distance is smooth. -/
theorem contDiff_sideHeight {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) (s : ℝ) :
    ContDiff ℝ ∞ (sideHeight f s) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × E × ℝ => f q.1 ((1 + s * q.2.2) • q.2.1) :=
    hf.comp (contDiff_fst.prodMk ((contDiff_const.add (contDiff_const.mul
      (contDiff_snd.comp contDiff_snd))).smul (contDiff_fst.comp contDiff_snd)))
  exact contDiff_const.mul ((h.norm_sq ℝ).sub contDiff_const)

/-- Its quotient by the height is smooth. -/
theorem contDiff_heightQuotient {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) (s : ℝ) :
    ContDiff ℝ ∞ (heightQuotient f s) := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : ℝ × E × ℝ) τ =>
      fderiv ℝ (sideHeight f s) (q.1, q.2.1, τ * q.2.2) (0, 0, 1)) ?_
  have hd : ContDiff ℝ ∞ (fderiv ℝ (sideHeight f s)) :=
    (contDiff_sideHeight hf s).fderiv_right (by simp)
  refine (hd.comp ?_).clm_apply contDiff_const
  exact (contDiff_fst.comp contDiff_fst).prodMk (((contDiff_fst.comp contDiff_snd).comp
    contDiff_fst).prodMk (contDiff_snd.mul ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)))

/-- Hadamard's lemma for it, at a point of the sphere. -/
theorem mul_heightQuotient {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) (s : ℝ) {t : ℝ}
    {u : E} (hu : ‖u‖ = 1) (hfix : f t u = u) (e : ℝ) :
    e * heightQuotient f s (t, u, e) = sideHeight f s (t, u, e) := by
  have hs := contDiff_sideHeight hf s
  have hg : ContDiff ℝ ∞ fun σ : ℝ => sideHeight f s (t, u, σ) :=
    hs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h0 : sideHeight f s (t, u, 0) = 0 := by simp [sideHeight, hfix, hu]
  have h := SmoothDivision.sub_mul_hadamard hg 0 e
  rw [sub_zero, h0, sub_zero] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hd : HasDerivAt (fun σ : ℝ => ((t, u, σ) : ℝ × E × ℝ)) (0, 0, 1) (τ * e) :=
    HasDerivAt.prodMk (hasDerivAt_const _ _)
      (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
  simpa [Function.comp_def] using
    ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (τ * e) hd).deriv.symm

/-- At height zero the quotient is the radial entry of the differential. -/
theorem heightQuotient_zero {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) {s : ℝ}
    (hs : s * s = 1) {t : ℝ} {u : E} (hfix : f t u = u) :
    heightQuotient f s (t, u, 0) = 2 * ⟪u, fderiv ℝ (f t) u u⟫ := by
  have hft : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hline : HasDerivAt (fun σ : ℝ => (1 + s * σ) • u) (s • u) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add 1).smul_const u
  have h1 : HasDerivAt (fun σ : ℝ => f t ((1 + s * σ) • u)) (fderiv ℝ (f t) u (s • u)) 0 :=
    ((hft.differentiable (by simp) u).hasFDerivAt.congr_fderiv rfl).comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have h2 := (h1.norm_sq.sub_const 1).const_mul s
  have hd : HasDerivAt (fun σ : ℝ => ((t, u, σ) : ℝ × E × ℝ)) (0, 0, 1) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _)
      (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
  have h3 := ((contDiff_sideHeight hf s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hd
  have h4 : fderiv ℝ (sideHeight f s) (t, u, 0) (0, 0, 1) =
      s * (2 * ⟪f t ((1 + s * 0) • u), fderiv ℝ (f t) u (s • u)⟫) :=
    h3.unique h2
  simp only [heightQuotient, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h4]
  simp only [mul_zero, add_zero, one_smul, hfix, map_smul, inner_smul_right]
  linear_combination (2 * ⟪u, fderiv ℝ (f t) u u⟫) * hs

/-- **A family of diffeomorphisms which starts at the identity and fixes the sphere points to
the sides it came from.** -/
theorem heightQuotient_pos {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f))
    (h0 : ∀ x, f 0 x = x) (hfix : ∀ t, ∀ u ∈ sphere (0 : E) 1, f t u = u)
    (hder : ∀ t x, Injective (fderiv ℝ (f t) x)) {s : ℝ} (hs : s * s = 1) (t : ℝ) {u : E}
    (hu : ‖u‖ = 1) : 0 < heightQuotient f s (t, u, 0) := by
  have hus : u ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hu
  have hne : ∀ t, heightQuotient f s (t, u, 0) ≠ 0 := by
    intro t hz
    rw [heightQuotient_zero hf hs (hfix t u hus)] at hz
    have hort : ⟪u, fderiv ℝ (f t) u u⟫ = 0 := by linarith
    set w : E := fderiv ℝ (f t) u u with hw
    have hft : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hγ : HasDerivAt (fun τ : ℝ => ‖u + τ • w‖⁻¹ • (u + τ • w)) w 0 := by
      have hl : HasDerivAt (fun τ : ℝ => u + τ • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
      have hn : HasDerivAt (fun τ : ℝ => ‖u + τ • w‖) 0 0 := by
        have hq := hl.norm_sq.sqrt (by simp [hu])
        simpa [hort, hu, Real.sqrt_sq (norm_nonneg _)] using hq
      simpa [hu] using (hn.fun_inv (by simp [hu])).fun_smul hl
    have hev : (fun τ : ℝ => f t (‖u + τ • w‖⁻¹ • (u + τ • w))) =ᶠ[𝓝 0]
        fun τ : ℝ => ‖u + τ • w‖⁻¹ • (u + τ • w) := by
      have hc : Tendsto (fun τ : ℝ => u + τ • w) (𝓝 0) (𝓝 u) := by
        simpa using (Continuous.tendsto (f := fun τ : ℝ => u + τ • w) (by fun_prop) 0)
      filter_upwards [hc.eventually_ne (norm_pos_iff.1 (hu ▸ one_pos))] with τ hτ
      exact hfix t _ (mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hτ)]))
    have h1 : HasDerivAt (fun τ : ℝ => f t (‖u + τ • w‖⁻¹ • (u + τ • w)))
        (fderiv ℝ (f t) u w) 0 :=
      (hft.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [hu])
    have h2 : fderiv ℝ (f t) u w = w := h1.unique (hγ.congr_of_eventuallyEq hev)
    have h3 : w = u := hder t u (h2.trans hw)
    rw [h3, real_inner_self_eq_norm_sq, hu] at hort
    norm_num at hort
  have hstart : 0 < heightQuotient f s (0, u, 0) := by
    rw [heightQuotient_zero hf hs (hfix 0 u hus), show f 0 = id from funext h0, fderiv_id]
    simp [hu]
  by_contra hcon
  have hc : ContinuousOn (fun t => heightQuotient f s (t, u, 0)) (uIcc 0 t) :=
    ((contDiff_heightQuotient hf s).continuous.comp (by fun_prop)).continuousOn
  obtain ⟨c, -, hc0⟩ := intermediate_value_uIcc hc
    (show (0 : ℝ) ∈ uIcc (heightQuotient f s (0, u, 0)) (heightQuotient f s (t, u, 0)) from
      mem_uIcc.2 (Or.inr ⟨not_lt.1 hcon, hstart.le⟩))
  exact hne c hc0

/-- The point at which the moved side reads a point. -/
def sidePoint (f : ℝ → E → E) (s : ℝ) (p : ℝ × E) : E :=
  f p.1 ((1 + s * doubleExp (s * (‖p.2‖ - 1))) • ‖p.2‖⁻¹ • p.2)

/-- The factor by which the moved side stretches the distance to the sphere. -/
def sideFactor (f : ℝ → E → E) (s : ℝ) (p : ℝ × E) : ℝ :=
  heightQuotient f s (p.1, ‖p.2‖⁻¹ • p.2, doubleExp (s * (‖p.2‖ - 1))) /
    (‖sidePoint f s p‖ + 1)

/-- The distance to the sphere after the flat conjugation. -/
def sideRise (f : ℝ → E → E) (s : ℝ) (p : ℝ × E) : ℝ :=
  s * (‖p.2‖ - 1) / (1 + s * (‖p.2‖ - 1) *
    Real.log (1 - expNegInvGlue (s * (‖p.2‖ - 1)) * Real.log (sideFactor f s p)))

/-- The flat conjugate of the side `s` of the family `f`. -/
def sideMap (f : ℝ → E → E) (s : ℝ) (p : ℝ × E) : E :=
  (1 + s * sideRise f s p) • ‖sidePoint f s p‖⁻¹ • sidePoint f s p

/-- The double exponential turns the corrected height into a product. -/
theorem doubleExp_rise {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h1 : 0 < 1 - expNegInvGlue r * Real.log c)
    (h2 : 0 < 1 + r * Real.log (1 - expNegInvGlue r * Real.log c)) :
    doubleExp (r / (1 + r * Real.log (1 - expNegInvGlue r * Real.log c))) = doubleExp r * c := by
  rw [doubleExp_eq (div_pos hr h2), doubleExp_eq hr, inv_div, add_div,
    mul_div_cancel_left₀ _ hr.ne', Real.exp_add, Real.exp_log h1,
    show expNegInvGlue r = Real.exp (-r⁻¹) by simp [expNegInvGlue, not_le.2 hr], one_div]
  have : -(Real.exp r⁻¹ * (1 - Real.exp (-r⁻¹) * Real.log c)) =
      -Real.exp r⁻¹ + Real.log c := by
    have he : Real.exp r⁻¹ * Real.exp (-r⁻¹) = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.log c * he
  rw [this, Real.exp_add, Real.exp_log hc]

/-- **The local form of the flat conjugation.** -/
theorem exists_flatConj {δ : ℝ} {θ θ' : ℝ → ℝ} (hθ : IsProfile δ θ θ') (hδ : 0 < δ)
    {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) (h0 : ∀ x, f 0 x = x)
    (hfix : ∀ t, ∀ u ∈ sphere (0 : E) 1, f t u = u)
    (hder : ∀ t x, Injective (fderiv ℝ (f t) x)) {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) {u : E}
    (hu : ‖u‖ = 1) :
    ContDiffAt ℝ ∞ (sideMap f s) (t, u) ∧ ∀ᶠ p in 𝓝 (t, u),
      (s * (‖p.2‖ - 1) ≤ 0 → sideMap f s p = p.2) ∧
      (0 < s * (‖p.2‖ - 1) → radial θ (sideMap f s p) = f p.1 (radial θ p.2)) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu0 : (t, u).2 ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
  have hn : ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖) (t, u) := contDiffAt_snd.norm ℝ hu0
  have hdir : ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖⁻¹ • p.2) (t, u) :=
    (hn.inv (norm_ne_zero_iff.2 hu0)).smul contDiffAt_snd
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × E => s * (‖p.2‖ - 1)) (t, u) :=
    contDiffAt_const.mul (hn.sub contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × E => doubleExp (s * (‖p.2‖ - 1))) (t, u) :=
    contDiff_doubleExp.contDiffAt.comp _ hr
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × E => expNegInvGlue (s * (‖p.2‖ - 1))) (t, u) :=
    expNegInvGlue.contDiff.contDiffAt.comp _ hr
  have hY : ContDiffAt ℝ ∞ (sidePoint f s) (t, u) :=
    hf.contDiffAt.comp _ (contDiffAt_fst.prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul hd)).smul hdir))
  have hY0 : sidePoint f s (t, u) = u := by
    simp [sidePoint, hu, doubleExp_of_nonpos, hfix t u (mem_sphere_zero_iff_norm.2 hu)]
  have hYn : ContDiffAt ℝ ∞ (fun p => ‖sidePoint f s p‖) (t, u) :=
    hY.norm ℝ (by rw [hY0]; exact hu0)
  have hF : ContDiffAt ℝ ∞ (sideFactor f s) (t, u) :=
    ((contDiff_heightQuotient hf s).contDiffAt.comp _
      (contDiffAt_fst.prodMk (hdir.prodMk hd))).div (hYn.add contDiffAt_const)
      (by positivity)
  have hF0 : 0 < sideFactor f s (t, u) := by
    simp only [sideFactor, hu, inv_one, one_smul]
    rw [show doubleExp (s * (1 - 1)) = 0 by simp [doubleExp_of_nonpos]]
    exact div_pos (heightQuotient_pos hf h0 hfix hder hss t hu) (by positivity)
  have hin : ContDiffAt ℝ ∞ (fun p : ℝ × E =>
      1 - expNegInvGlue (s * (‖p.2‖ - 1)) * Real.log (sideFactor f s p)) (t, u) :=
    contDiffAt_const.sub (hq.mul (hF.log hF0.ne'))
  have hden : ContDiffAt ℝ ∞ (fun p : ℝ × E => 1 + s * (‖p.2‖ - 1) *
      Real.log (1 - expNegInvGlue (s * (‖p.2‖ - 1)) * Real.log (sideFactor f s p))) (t, u) :=
    contDiffAt_const.add (hr.mul (hin.log (by simp [hu])))
  have hR : ContDiffAt ℝ ∞ (sideRise f s) (t, u) := hr.div hden (by simp [hu])
  have hR0 : sideRise f s (t, u) = 0 := by simp [sideRise, hu]
  refine ⟨(contDiffAt_const.add (contDiffAt_const.mul hR)).smul
    ((hYn.inv (by simp [hY0, hu])).smul hY), ?_⟩
  have e1 := hn.continuousAt.eventually_ne (show ‖(t, u).2‖ ≠ 0 by simp [hu])
  have e2 := hYn.continuousAt.eventually_ne (show ‖sidePoint f s (t, u)‖ ≠ 0 by simp [hY0, hu])
  have e3 := continuousAt_const.eventually_lt hin.continuousAt
    (show (0 : ℝ) < 1 - expNegInvGlue (s * (‖(t, u).2‖ - 1)) *
      Real.log (sideFactor f s (t, u)) by simp [hu])
  have e4 := continuousAt_const.eventually_lt hden.continuousAt
    (show (0 : ℝ) < 1 + s * (‖(t, u).2‖ - 1) * Real.log (1 - expNegInvGlue
      (s * (‖(t, u).2‖ - 1)) * Real.log (sideFactor f s (t, u))) by simp [hu])
  have e5 := continuousAt_const.eventually_lt hF.continuousAt hF0
  have e6 := hR.continuousAt.eventually_lt continuousAt_const
    (show sideRise f s (t, u) < min (δ / 2) 1 by rw [hR0]; positivity)
  have e7 := hr.continuousAt.eventually_lt continuousAt_const
    (show s * (‖(t, u).2‖ - 1) < min (δ / 2) 1 by simp [hu]; positivity)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7] with p h1 h2 h3 h4 h5 h6 h7
  have hp : p.2 ≠ 0 := norm_ne_zero_iff.1 h1
  set r := s * (‖p.2‖ - 1) with hrdef
  set v := ‖p.2‖⁻¹ • p.2 with hv
  have hv1 : ‖v‖ = 1 := by simp [hv, norm_smul, h1]
  have hvs : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hv1
  constructor
  · intro hle
    have hyv : sidePoint f s p = v := by
      simp [sidePoint, ← hrdef, doubleExp_of_nonpos hle, ← hv, hfix _ v hvs]
    have hrise : sideRise f s p = r := by
      simp [sideRise, ← hrdef, expNegInvGlue.zero_of_nonpos hle]
    rw [sideMap, hrise, hyv, hv1, inv_one, one_smul, hrdef, ← mul_assoc, hss, one_mul,
      add_sub_cancel, hv, smul_smul, mul_inv_cancel₀ h1, one_smul]
  · intro hpos
    have hodd : ∀ x, θ (s * x) = s * θ x := by
      rcases hs with rfl | rfl <;> simp [hθ.odd]
    have hrr : ‖p.2‖ - 1 = s * r := by rw [hrdef, ← mul_assoc, hss, one_mul]
    have hrad : radial θ p.2 = (1 + s * doubleExp r) • v := by
      rw [show radial θ p.2 = (1 + θ (‖p.2‖ - 1)) • v from rfl, hrr, hodd,
        hθ.eq_doubleExp r hpos (h7.trans_le (min_le_left _ _))]
    set Y := sidePoint f s p with hYdef
    have hYf : f p.1 (radial θ p.2) = Y := by rw [hrad]; rfl
    have hRpos : 0 < sideRise f s p := div_pos hpos h4
    have key := doubleExp_rise hpos h5 h3 h4
    have hprod : doubleExp r * sideFactor f s p = s * (‖Y‖ - 1) := by
      rw [sideFactor, ← hrdef, ← hv, mul_div_assoc', mul_heightQuotient hf s hv1 (hfix _ v hvs),
        show sideHeight f s (p.1, v, doubleExp r) = s * (‖Y‖ ^ 2 - 1) from rfl]
      rw [div_eq_iff (by positivity)]
      ring
    have hθR : θ (s * sideRise f s p) = ‖Y‖ - 1 := by
      rw [hodd, hθ.eq_doubleExp _ hRpos (h6.trans_le (min_le_left _ _)),
        show sideRise f s p = r / (1 + r * Real.log (1 - expNegInvGlue r *
          Real.log (sideFactor f s p))) from rfl, key, hprod, ← mul_assoc, hss, one_mul]
    have hc : 0 < 1 + s * sideRise f s p := by
      have := h6.trans_le (min_le_right _ _)
      rcases hs with rfl | rfl <;> linarith
    have hYu : ‖‖Y‖⁻¹ • Y‖ = 1 := by simp [norm_smul, h2]
    rw [hYf, sideMap, ← hYdef, radial_smul θ hYu hc, add_sub_cancel_left, hθR, add_sub_cancel,
      smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- The family with a corner: `B` on the closed ball, `A` outside. -/
def corner (A B : ℝ → E → E) (t : ℝ) (x : E) : E := if ‖x‖ ≤ 1 then B t x else A t x

/-- A family of bijections which starts at the identity and fixes the sphere keeps the two
sides. -/
theorem sign_eq {f : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f)) (h0 : ∀ x, f 0 x = x)
    (hinj : ∀ t, Injective (f t)) (hfix : ∀ t, ∀ u ∈ sphere (0 : E) 1, f t u = u) (t : ℝ) {x : E} :
    (‖f t x‖ < 1 ↔ ‖x‖ < 1) ∧ (‖f t x‖ = 1 ↔ ‖x‖ = 1) := by
  rcases eq_or_ne ‖x‖ 1 with h | h
  · simp [hfix t x (mem_sphere_zero_iff_norm.2 h), h]
  have hne : ∀ t, ‖f t x‖ ≠ 1 := fun t ht => by
    have hx := hinj t (hfix t (f t x) (mem_sphere_zero_iff_norm.2 ht))
    exact h (hx ▸ ht)
  refine ⟨?_, iff_of_false (hne t) h⟩
  have hc : ContinuousOn (fun t => ‖f t x‖) (uIcc 0 t) :=
    (continuous_norm.comp (hf.continuous.comp (Continuous.prodMk_left x))).continuousOn
  have hno : (1 : ℝ) ∉ uIcc ‖f 0 x‖ ‖f t x‖ := fun hmem => by
    obtain ⟨c, -, hc1⟩ := intermediate_value_uIcc hc hmem
    exact hne c hc1
  rw [h0, mem_uIcc, not_or, not_and_or, not_and_or] at hno
  rcases lt_or_gt_of_ne h with hx | hx
  · refine iff_of_true ((hne t).lt_or_gt.resolve_right fun hlt => ?_) hx
    exact hno.1.elim (absurd hx.le) (absurd hlt.le)
  · refine iff_of_false (fun hlt => ?_) (not_lt.2 hx.le)
    exact hno.2.elim (absurd hlt.le) (absurd hx.le)

/-- The corner family keeps the two sides. -/
theorem norm_corner {A B : ℝ → E → E} (hA : ContDiff ℝ ∞ (uncurry A))
    (hB : ContDiff ℝ ∞ (uncurry B)) (hA0 : ∀ x, A 0 x = x) (hB0 : ∀ x, B 0 x = x)
    (hAi : ∀ t, Injective (A t)) (hBi : ∀ t, Injective (B t))
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E) 1, A t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E) 1, B t u = u) (t : ℝ) (x : E) :
    (‖corner A B t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖corner A B t x‖ = 1 ↔ ‖x‖ = 1) := by
  unfold corner
  split_ifs with hx
  · have h := sign_eq hB hB0 hBi hBf t (x := x)
    refine ⟨iff_of_true ?_ hx, h.2⟩
    rcases hx.lt_or_eq with h' | h'
    · exact (h.1.2 h').le
    · exact (h.2.2 h').le
  · have h := sign_eq hA hA0 hAi hAf t (x := x)
    refine ⟨iff_of_false (fun hle => ?_) hx, h.2⟩
    rcases hle.lt_or_eq with h' | h'
    · exact hx (h.1.1 h').le
    · exact hx (h.2.1 h').le

/-- **The conjugate is smooth.** -/
theorem contDiff_conj {δ : ℝ} {θ θ' : ℝ → ℝ} (hθ : IsProfile δ θ θ') (hδ : 0 < δ) (hδ1 : δ < 1)
    {A B : ℝ → E → E} (hA : ContDiff ℝ ∞ (uncurry A)) (hB : ContDiff ℝ ∞ (uncurry B))
    (hA0 : ∀ x, A 0 x = x) (hB0 : ∀ x, B 0 x = x)
    (hAi : ∀ t, Injective (A t)) (hBi : ∀ t, Injective (B t))
    (hAd : ∀ t x, Injective (fderiv ℝ (A t) x)) (hBd : ∀ t x, Injective (fderiv ℝ (B t) x))
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E) 1, A t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E) 1, B t u = u) :
    ContDiff ℝ ∞ (uncurry fun t x => radial θ' (corner A B t (radial θ x))) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases eq_or_ne ‖p.2‖ 1 with hp | hp
  · -- at the sphere
    obtain ⟨t, u⟩ := p
    change ‖u‖ = 1 at hp
    obtain ⟨hcp, hep⟩ := exists_flatConj hθ hδ hA hA0 hAf hAd (s := 1) (Or.inl rfl) t hp
    obtain ⟨hcm, hem⟩ := exists_flatConj hθ hδ hB hB0 hBf hBd (s := -1) (Or.inr rfl) t hp
    refine ((hcp.add hcm).sub contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hep, hem, (continuous_snd.norm.continuousAt
      (x := (t, u))).eventually_ne (show ‖(t, u).2‖ ≠ 0 by simp [hp])] with q hq hq' hq0
    show radial θ' (corner A B q.1 (radial θ q.2)) = _
    simp only [one_mul] at *
    have hq0' : q.2 ≠ 0 := norm_ne_zero_iff.1 hq0
    have hnr : ‖radial θ q.2‖ = 1 + θ (‖q.2‖ - 1) :=
      norm_radial hq0' (hθ.neg_one_lt hδ1.le (by linarith [norm_pos_iff.2 hq0']))
    rcases le_or_gt ‖q.2‖ 1 with h | h
    · rw [hq.1 (by linarith), add_sub_cancel_left]
      rcases h.lt_or_eq with h' | h'
      · have hθn : θ (‖q.2‖ - 1) < 0 := hθ.neg_iff.2 (by linarith)
        rw [corner, if_pos (by linarith), ← hq'.2 (by linarith), hθ.radial_inv_radial hδ1.le]
      · rw [hq'.1 (by linarith), radial_eq_self (θ := θ) (by simp [h', hθ.map_zero]),
          corner, if_pos h'.le, hBf _ _ (mem_sphere_zero_iff_norm.2 h')]
        exact radial_eq_self (by
          rw [h', sub_self]
          conv_lhs => rw [← hθ.map_zero, hθ.left_inv])
    · have hθp : 0 < θ (‖q.2‖ - 1) := hθ.pos_iff.2 (by linarith)
      rw [hq'.1 (by linarith), add_sub_cancel_right, corner, if_neg (by linarith),
        ← hq.2 (by linarith), hθ.radial_inv_radial hδ1.le]
  · -- off the sphere
    have hrad := (hθ.contDiff_radial (E := E) hδ1).contDiffAt (x := p.2)
    have hne : ‖radial θ p.2‖ ≠ 1 := by
      rcases eq_or_ne p.2 0 with h0 | h0
      · simp [radial, h0]
      rw [norm_radial h0 (hθ.neg_one_lt hδ1.le (by linarith [norm_pos_iff.2 h0]))]
      intro h
      refine hp (sub_eq_zero.1 (hθ.strictMono.injective ?_))
      rw [hθ.map_zero]
      linarith
    have hc : ContDiffAt ℝ ∞ (fun q : ℝ × E => corner A B q.1 (radial θ q.2)) p := by
      have hcont : ContinuousAt (fun q : ℝ × E => ‖radial θ q.2‖) p :=
        ((hθ.contDiff_radial hδ1).continuous.comp continuous_snd).norm.continuousAt
      have hqq : ContDiffAt ℝ ∞ (fun q : ℝ × E => (q.1, radial θ q.2)) p :=
        contDiffAt_fst.prodMk (hrad.comp p contDiffAt_snd)
      rcases lt_or_gt_of_ne hne with h | h
      · refine (hB.contDiffAt.comp p hqq).congr_of_eventuallyEq ?_
        filter_upwards [hcont.eventually_lt continuousAt_const h] with q hq
        simp [corner, hq.le]
      · refine (hA.contDiffAt.comp p hqq).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_const.eventually_lt hcont h] with q hq
        simp [corner, not_le.2 hq]
    refine (hθ.contDiffAt_radial_inv hδ1 ?_).comp p hc
    rw [Ne, (norm_corner hA hB hA0 hB0 hAi hBi hAf hBf p.1 _).2]
    exact hne

end Flatten

open Flatten Manifold in
/-- **Two isotopies on the two sides of the sphere are smoothed into one.**  Let `G t` be `B t` on
the closed unit ball and `A t` outside it, for families `A` and `B` supported in an open set `O`
around the sphere which fix the sphere, let `P` be closed, off the sphere and fixed by all `G t`,
and let `C` and `G 1 '' C` be cones over `L` in the shell of width `a`.  Then a family `F`
supported in `O` fixes `P`, carries `C` to `G 1 '' C`, and agrees with `G` at time `1` outside
that shell.  At time `1` it is the conjugate of `G` by the radial map of a profile. -/
theorem exists_flattened [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    (hOS : sphere (0 : E) 1 ⊆ O) {A B : ℝ → E → E} (hA : IsSupportedFamily O A)
    (hB : IsSupportedFamily O B) (hAf : ∀ t, ∀ u ∈ sphere (0 : E) 1, A t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E) 1, B t u = u) {P : Set E} (hP : IsClosed P)
    (hPS : Disjoint P (sphere (0 : E) 1))
    (hPG : ∀ t, ∀ x ∈ P, (if ‖x‖ ≤ 1 then B t x else A t x) = x) {C L : Set E} {a : ℝ}
    (ha : 0 < a) (hC : ∀ x, |‖x‖ - 1| < a → (x ∈ C ↔ ‖x‖⁻¹ • x ∈ L))
    (hC' : ∀ x, |‖x‖ - 1| < a →
      (x ∈ (fun y => if ‖y‖ ≤ 1 then B 1 y else A 1 y) '' C ↔ ‖x‖⁻¹ • x ∈ L)) :
    ∃ F, IsSupportedFamily O F ∧ (∀ t, ∀ x ∈ P, F t x = x) ∧
      F 1 '' C = (fun y => if ‖y‖ ≤ 1 then B 1 y else A 1 y) '' C ∧
      (∀ x, a ≤ |‖x‖ - 1| → F 1 x = if ‖x‖ ≤ 1 then B 1 x else A 1 x) ∧
      ∃ δ θ θ', IsProfile δ θ θ' ∧ δ < a ∧ δ < 1 ∧ ∀ x, F 1 x =
        radial θ' (if ‖radial θ x‖ ≤ 1 then B 1 (radial θ x) else A 1 (radial θ x)) := by
  obtain ⟨A', hA', hAinv⟩ := hA.exists_inverse
  obtain ⟨B', hB', hBinv⟩ := hB.exists_inverse
  obtain ⟨-, hA0, -, CA, hCA, hCAO, hAid⟩ := id hA
  obtain ⟨-, hB0, -, CB, hCB, hCBO, hBid⟩ := id hB
  have hAi := fun t => (hA.bijective t).1
  have hBi := fun t => (hB.bijective t).1
  -- images of the far points at time one stay off the sphere
  have hfar : IsClosed {x : E | a ≤ |‖x‖ - 1|} := isClosed_le continuous_const (by fun_prop)
  set KA := A 1 '' (CA ∩ {x | a ≤ |‖x‖ - 1|}) with hKA
  set KB := B 1 '' (CB ∩ {x | a ≤ |‖x‖ - 1|}) with hKB
  have hKAc : IsClosed KA :=
    ((hCA.inter_right hfar).image (hA.contDiff 1).continuous).isClosed
  have hKBc : IsClosed KB :=
    ((hCB.inter_right hfar).image (hB.contDiff 1).continuous).isClosed
  set W := O ∩ Pᶜ ∩ KAᶜ ∩ KBᶜ with hW
  have hSW : sphere (0 : E) 1 ⊆ W := by
    intro u hu
    refine ⟨⟨⟨hOS hu, fun h => hPS.le_bot ⟨h, hu⟩⟩, ?_⟩, ?_⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      have := ((sign_eq hA.1 hA0 hAi hAf 1 (x := x)).2).1 (mem_sphere_zero_iff_norm.1 hu)
      simp only [mem_ofPred_eq, this, sub_self, abs_zero] at hx
      exact absurd hx (not_le.2 ha)
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      have := ((sign_eq hB.1 hB0 hBi hBf 1 (x := x)).2).1 (mem_sphere_zero_iff_norm.1 hu)
      simp only [mem_ofPred_eq, this, sub_self, abs_zero] at hx
      exact absurd hx (not_le.2 ha)
  obtain ⟨ε, hε, hεW⟩ := (isCompact_sphere (0 : E) 1).exists_thickening_subset_open
    (((hO.inter hP.isOpen_compl).inter hKAc.isOpen_compl).inter hKBc.isOpen_compl) hSW
  set δ := min (ε / 2) (min (a / 2) (1 / 2)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hδa : δ < a := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hshell : ∀ x : E, |‖x‖ - 1| ≤ δ → x ∈ W := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; norm_num at hx; linarith
    refine hεW (mem_thickening_iff.2 ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
      simp [norm_smul, hx0]), ?_⟩)
    have : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm,
      sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (by linarith)
  obtain ⟨θ, θ', hθ⟩ := exists_profile hδ
  have hout : ∀ x : E, x ∉ W → radial θ x = x ∧ radial θ' x = x := fun x hx =>
    have h : δ ≤ |‖x‖ - 1| := le_of_not_ge fun h => hx (hshell x h)
    ⟨hθ.radial_eq h, hθ.radial_inv_eq h⟩
  set G := corner A B with hG
  set G' := corner A' B' with hG'
  have hA'0 : ∀ x, A' 0 x = x := fun x => by
    conv_lhs => rw [← hA0 x]
    exact (hAinv 0 x).1
  have hB'0 : ∀ x, B' 0 x = x := fun x => by
    conv_lhs => rw [← hB0 x]
    exact (hBinv 0 x).1
  have hA'f : ∀ t, ∀ u ∈ sphere (0 : E) 1, A' t u = u := fun t u hu => by
    conv_lhs => rw [← hAf t u hu]
    exact (hAinv t u).1
  have hB'f : ∀ t, ∀ u ∈ sphere (0 : E) 1, B' t u = u := fun t u hu => by
    conv_lhs => rw [← hBf t u hu]
    exact (hBinv t u).1
  have hA'i := fun t => (hA'.bijective t).1
  have hB'i := fun t => (hB'.bijective t).1
  have hside := norm_corner hA.1 hB.1 hA0 hB0 hAi hBi hAf hBf
  have hside' := norm_corner hA'.1 hB'.1 hA'0 hB'0 hA'i hB'i hA'f hB'f
  have hGG' : ∀ t x, G' t (G t x) = x ∧ G t (G' t x) = x := by
    intro t x
    refine ⟨?_, ?_⟩
    · have := (hside t x).1
      simp only [hG, hG', corner] at this ⊢
      by_cases hx : ‖x‖ ≤ 1
      · rw [if_pos hx] at this ⊢
        rw [if_pos (this.2 hx), (hBinv t x).1]
      · rw [if_neg hx] at this ⊢
        rw [if_neg fun h => hx (this.1 h), (hAinv t x).1]
    · have := (hside' t x).1
      simp only [hG, hG', corner] at this ⊢
      by_cases hx : ‖x‖ ≤ 1
      · rw [if_pos hx] at this ⊢
        rw [if_pos (this.2 hx), (hBinv t x).2]
      · rw [if_neg hx] at this ⊢
        rw [if_neg fun h => hx (this.1 h), (hAinv t x).2]
  have hder : ∀ {Z : ℝ → E → E}, IsSupportedFamily O Z → ∀ t x, Injective (fderiv ℝ (Z t) x) :=
    fun hZ t x => (hZ.bijective_fderiv t x).1
  set F := fun t x => radial θ' (G t (radial θ x)) with hFdef
  have hCeq : ∀ x, (radial θ x ∈ C ↔ x ∈ C) := by
    intro x
    rcases lt_or_ge |‖x‖ - 1| δ with h | h
    · have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h; linarith
      have hn := norm_radial hx0 (hθ.neg_one_lt hδ1.le (by linarith [norm_pos_iff.2 hx0]))
      have hb : |θ (‖x‖ - 1)| < δ := hθ.abs_lt hδ h
      rw [hC _ (by rw [hn, add_sub_cancel_left]; linarith), hC x (by linarith), hn]
      rw [show radial θ x = (1 + θ (‖x‖ - 1)) • ‖x‖⁻¹ • x from rfl, smul_smul,
        inv_mul_cancel₀ (by linarith [neg_le_of_abs_le hb.le]), one_smul]
    · rw [hθ.radial_eq h]
  have hC'eq : ∀ x, (radial θ x ∈ G 1 '' C ↔ x ∈ G 1 '' C) := by
    intro x
    rcases lt_or_ge |‖x‖ - 1| δ with h | h
    · have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h; linarith
      have hn := norm_radial hx0 (hθ.neg_one_lt hδ1.le (by linarith [norm_pos_iff.2 hx0]))
      have hb : |θ (‖x‖ - 1)| < δ := hθ.abs_lt hδ h
      rw [show G 1 = fun y => if ‖y‖ ≤ 1 then B 1 y else A 1 y from rfl,
        hC' _ (by rw [hn, add_sub_cancel_left]; linarith), hC' x (by linarith), hn]
      rw [show radial θ x = (1 + θ (‖x‖ - 1)) • ‖x‖⁻¹ • x from rfl, smul_smul,
        inv_mul_cancel₀ (by linarith [neg_le_of_abs_le hb.le]), one_smul]
    · rw [hθ.radial_eq h]
  refine ⟨F, ⟨contDiff_conj hθ hδ hδ1 hA.1 hB.1 hA0 hB0 hAi hBi (hder hA) (hder hB) hAf hBf,
    fun x => ?_, ⟨fun t x => radial θ' (G' t (radial θ x)),
      contDiff_conj hθ hδ hδ1 hA'.1 hB'.1 hA'0 hB'0 hA'i hB'i (hder hA') (hder hB') hA'f hB'f,
      fun t x => ⟨?_, ?_⟩⟩, CA ∪ CB ∪ {x | |‖x‖ - 1| ≤ δ}, ?_, ?_, fun t x hx => ?_⟩,
    fun t x hx => ?_, ?_, fun x hx => ?_, δ, θ, θ', hθ, hδa, hδ1, fun x => rfl⟩
  · have : G 0 (radial θ x) = radial θ x := by simp [hG, corner, hA0, hB0]
    simp [hFdef, this, hθ.radial_inv_radial hδ1.le]
  · simp only [hFdef, hθ.radial_radial_inv hδ1.le, (hGG' t _).1, hθ.radial_inv_radial hδ1.le]
  · simp only [hFdef, hθ.radial_radial_inv hδ1.le, (hGG' t _).2, hθ.radial_inv_radial hδ1.le]
  · refine (hCA.union hCB).union (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_)
    refine (isBounded_closedBall (x := (0 : E)) (r := 2)).subset fun x hx => ?_
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right] at hx ⊢
    linarith [le_abs_self (‖x‖ - 1)]
  · exact union_subset (union_subset hCAO hCBO) fun x hx => (hshell x hx).1.1.1
  · simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hx
    show radial θ' (G t (radial θ x)) = x
    rw [hθ.radial_eq hx.2.le]
    simp only [hG, corner, hAid t x hx.1.1, hBid t x hx.1.2, ite_self, hθ.radial_inv_eq hx.2.le]
  · have h := hout x fun h => h.1.1.2 hx
    show radial θ' (G t (radial θ x)) = x
    rw [h.1, show G t x = x from hPG t x hx, h.2]
  · show (fun x => radial θ' (G 1 (radial θ x))) '' C = G 1 '' C
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine (hC'eq _).1 ?_
      show radial θ (radial θ' _) ∈ _
      rw [hθ.radial_radial_inv hδ1.le]
      exact mem_image_of_mem _ ((hCeq x).2 hx)
    · intro hy
      obtain ⟨z, hz, hzy⟩ := (hC'eq y).2 hy
      refine ⟨radial θ' z, (hCeq _).1 (by rwa [hθ.radial_radial_inv hδ1.le]), ?_⟩
      show radial θ' (G 1 (radial θ (radial θ' z))) = y
      rw [hθ.radial_radial_inv hδ1.le, hzy, hθ.radial_inv_radial hδ1.le]
  · show radial θ' (G 1 (radial θ x)) = G 1 x
    rw [hθ.radial_eq (hδa.le.trans hx)]
    have key : δ ≤ |‖G 1 x‖ - 1| := by
      simp only [hG, corner]
      split_ifs
      · by_cases hm : x ∈ CB
        · exact le_of_not_ge fun h => (hshell _ h).2 ⟨x, ⟨hm, hx⟩, rfl⟩
        · rw [hBid 1 x hm]; exact hδa.le.trans hx
      · by_cases hm : x ∈ CA
        · exact le_of_not_ge fun h => (hshell _ h).1.2 ⟨x, ⟨hm, hx⟩, rfl⟩
        · rw [hAid 1 x hm]; exact hδa.le.trans hx
    exact hθ.radial_inv_eq key

end FloerLinks.LinkedBall

end
