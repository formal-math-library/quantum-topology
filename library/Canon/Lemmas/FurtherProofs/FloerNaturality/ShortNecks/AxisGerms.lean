/-
Germs of maps of the plane that keep the axes or an interval.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.CapDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Germs that keep the axes

The germ at the origin of a diffeomorphism of the plane that keeps both axes and their directions is
the germ of the end of an isotopy that keeps the axes and has its support near the origin. So is the
germ along an open interval of the real axis of a diffeomorphism that keeps the interval and is the
identity near its ends.

## Main results

* `FurtherProofs.FloerNaturality.exists_supportedFamily_turn`: germs that keep both axes.
* `FurtherProofs.FloerNaturality.exists_supportedFamily_edge`: germs along an interval.

Route: interpolate linearly between the identity and the germ and extend the isotopy.
-/

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- A function that grows in the direction `e` and vanishes at the foot of a point has the sign of
the coordinate `ℓ` there. -/
private theorem mul_pos_of_fderiv_pos {g : ℂ → ℝ} {B : Set ℂ} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hg : DifferentiableOn ℝ g B) {ℓ : ℂ →L[ℝ] ℝ} {e : ℂ} (hpos : ∀ y ∈ B, 0 < fderiv ℝ g y e)
    {y : ℂ} (hy : y ∈ B) (hy0 : y - ℓ y • e ∈ B) (h0 : g (y - ℓ y • e) = 0) (hne : ℓ y ≠ 0) :
    0 < ℓ y * g y := by
  let c : ℝ → ℂ := fun t => (y - ℓ y • e) + t • e
  have hc : Continuous c := by fun_prop
  have hcd : ∀ t, HasDerivAt c e t := fun t => by
    have h := ((hasDerivAt_id t).smul_const e).const_add (y - ℓ y • e)
    rwa [one_smul] at h
  have hD : Convex ℝ (c ⁻¹' B) := by
    have h : c = AffineMap.lineMap (y - ℓ y • e) (y - ℓ y • e + e) := by
      funext t
      simp [c, AffineMap.lineMap_apply, add_comm]
    rw [h]
    exact hB.affine_preimage _
  have hd : ∀ t ∈ c ⁻¹' B, HasDerivAt (fun t => g (c t)) (fderiv ℝ g (c t) e) t := fun t ht =>
    ((hg.differentiableAt (hBo.mem_nhds ht)).hasFDerivAt).comp_hasDerivAt t (hcd t)
  have hm : StrictMonoOn (fun t => g (c t)) (c ⁻¹' B) :=
    strictMonoOn_of_deriv_pos hD (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        rw [(hd t ht').deriv]
        exact hpos _ ht'
  have h1 : c 0 = y - ℓ y • e := by simp [c]
  have h2 : c (ℓ y) = y := by simp [c]
  have m1 : (0 : ℝ) ∈ c ⁻¹' B := by rwa [mem_preimage, h1]
  have m2 : ℓ y ∈ c ⁻¹' B := by rwa [mem_preimage, h2]
  rcases hne.lt_or_gt with h | h
  · have := hm m2 m1 h
    simp only [h1, h2, h0] at this
    exact mul_pos_of_neg_of_neg h this
  · have := hm m1 m2 h
    simp only [h1, h2, h0] at this
    exact mul_pos h this

/-- The maps between the identity and a map that grows along both axes have bijective
differentials. -/
private theorem bijective_fderiv_interpolation {φ : ℂ → ℂ} {y : ℂ} (hφ : DifferentiableAt ℝ φ y)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h1 : (fderiv ℝ φ y 1).im = 0)
    (h1' : 0 < (fderiv ℝ φ y 1).re) (hI : 0 < (fderiv ℝ φ y Complex.I).im) :
    Bijective (fderiv ℝ (fun y => y + s • (φ y - y)) y) := by
  set L := fderiv ℝ φ y
  have hd : HasFDerivAt (fun y => y + s • (φ y - y))
      (ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ)) y :=
    (hasFDerivAt_id y).add ((hφ.hasFDerivAt.sub (hasFDerivAt_id y)).const_smul s)
  rw [hd.fderiv]
  have hinj : Injective (ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hL : L v = v.re • L 1 + v.im • L Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    have hv' : v + s • (L v - v) = 0 := hv
    rw [hL] at hv'
    have e1 := congrArg Complex.im hv'
    have e2 := congrArg Complex.re hv'
    simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, Complex.add_re, Complex.smul_re,
      Complex.sub_re, smul_eq_mul, h1, Complex.zero_im, Complex.zero_re] at e1 e2
    have hp : ∀ a : ℝ, 0 < a → 0 < 1 - s + s * a := fun a ha => by
      rcases hs.1.eq_or_lt with rfl | h
      · norm_num
      · linarith [mul_pos h ha, hs.2]
    have h3 : v.im = 0 := by
      have : (1 - s + s * (L Complex.I).im) * v.im = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left (hp _ hI).ne'
    have h4 : v.re = 0 := by
      rw [h3] at e2
      have : (1 - s + s * (L 1).re) * v.re = 0 := by linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left (hp _ h1').ne'
    exact Complex.ext h4 h3
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.id ℝ ℂ +
    s • (L - ContinuousLinearMap.id ℝ ℂ) : ℂ →ₗ[ℝ] ℂ)) hinj⟩

/-- A map that keeps the real axis has real derivative along it. -/
private theorem im_fderiv_one_eq_zero {φ : ℂ → ℂ} {W : Set ℂ} (hφ : DifferentiableAt ℝ φ 0)
    (hW : W ∈ 𝓝 0) (him : ∀ y ∈ W, (φ y).im = 0 ↔ y.im = 0) : (fderiv ℝ φ 0 1).im = 0 := by
  have h : HasDerivAt (fun t : ℝ => (φ t).im) (fderiv ℝ φ 0 1).im 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp))
  refine h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [(Complex.continuous_ofReal.tendsto' (0 : ℝ) 0 (by simp)).eventually hW] with t ht
  exact (him _ ht).2 (Complex.ofReal_im t)

/-- Germs that keep the axes and their directions. -/
private theorem exists_supportedFamily_axes {φ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W)
    (h0 : (0 : ℂ) ∈ W) (hφ : ContDiffOn ℝ ∞ φ W) (him : ∀ y ∈ W, (φ y).im = 0 ↔ y.im = 0)
    (hre : ∀ y ∈ W, (φ y).re = 0 ↔ y.re = 0) (h1 : 0 < (fderiv ℝ φ 0 1).re)
    (hI : 0 < (fderiv ℝ φ 0 Complex.I).im) (hO : IsOpen O) (h0O : (0 : ℂ) ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t x, (Θ t x).im = 0 ↔ x.im = 0) ∧
      (∀ t x, (Θ t x).re = 0 ↔ x.re = 0) ∧ ∀ᶠ y in 𝓝 0, Θ 1 y = φ y := by
  have hd : ∀ y ∈ W, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hc : ContinuousAt (fderiv ℝ φ) 0 :=
    (hφ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0)
  have hφ0 : φ 0 = 0 := Complex.ext ((hre 0 h0).2 rfl) ((him 0 h0).2 rfl)
  -- a ball in which both coordinates grow
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ W ∧ 0 < (fderiv ℝ φ y 1).re ∧
      0 < (fderiv ℝ φ y Complex.I).im := by
    refine (hW.eventually_mem h0).and (Filter.Eventually.and ?_ ?_)
    · exact (Complex.continuous_re.continuousAt.comp
        (hc.clm_apply continuousAt_const)).eventually (lt_mem_nhds h1)
    · exact (Complex.continuous_im.continuousAt.comp
        (hc.clm_apply continuousAt_const)).eventually (lt_mem_nhds hI)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B : Set ℂ := Metric.ball 0 r
  have hBW : B ⊆ W := fun y hy => (hB y hy).1
  have hpos : ∀ ℓ : ℂ →L[ℝ] ℝ, ∀ e : ℂ, (∀ y ∈ B, 0 < ℓ (fderiv ℝ φ y e)) →
      (∀ y, ‖y - ℓ y • e‖ ≤ ‖y‖) → ℓ e = 1 → (∀ y ∈ W, ℓ (φ y) = 0 ↔ ℓ y = 0) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, ℓ (y + s • (φ y - y)) = 0 ↔ ℓ y = 0 := by
    intro ℓ e he hn he1 hℓ s hs y hy
    have hv : ℓ (y + s • (φ y - y)) = (1 - s) * ℓ y + s * ℓ (φ y) := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      ring
    rw [hv]
    refine ⟨fun h => ?_, fun h => by rw [h, (hℓ y (hBW hy)).2 h]; ring⟩
    by_contra hne
    have hy0 : y - ℓ y • e ∈ B := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact (hn y).trans_lt hy
    have hp : 0 < ℓ y * ℓ (φ y) := by
      refine mul_pos_of_fderiv_pos (g := fun y => ℓ (φ y)) (convex_ball 0 r) Metric.isOpen_ball
        (fun z hz => (ℓ.differentiableAt.comp z (hd z (hBW hz))).differentiableWithinAt)
        (fun z hz => ?_) hy hy0 ((hℓ _ (hBW hy0)).2 ?_) hne
      · have h3 : HasFDerivAt (fun y => ℓ (φ y)) (ℓ.comp (fderiv ℝ φ z)) z :=
          ℓ.hasFDerivAt.comp z (hd z (hBW hz)).hasFDerivAt
        rw [h3.fderiv]
        exact he z hz
      · rw [map_sub, map_smul, he1, smul_eq_mul, mul_one, sub_self]
    have h2 : (1 - s) * ℓ y ^ 2 + s * (ℓ y * ℓ (φ y)) = 0 := by linear_combination ℓ y * h
    have h3 := sq_pos_of_ne_zero hne
    rcases hs.1.eq_or_lt with rfl | h
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) h3.le, mul_pos h hp]
  have hf : ContDiffOn ℝ ∞ (uncurry fun (s : ℝ) (y : ℂ) => y + s • (φ y - y)) (univ ×ˢ B) :=
    contDiffOn_snd.add (contDiffOn_fst.smul (((hφ.mono hBW).comp contDiffOn_snd
      fun p hp => hp.2).sub contDiffOn_snd))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Set ℂ),
      Bijective (fderiv ℝ (fun y => y + s • (φ y - y)) y) := by
    rintro s hs _ rfl
    exact bijective_fderiv_interpolation (hd 0 h0) hs
      (im_fderiv_one_eq_zero (hd 0 h0) (hW.mem_nhds h0) him) h1 hI
  obtain ⟨Θ, τ, hΘ, -, hA, -, -, hτ, -, hag⟩ := exists_supportedFamily_extending_keeping
    (V := ∅) isCompact_singleton Metric.isOpen_ball
    (singleton_subset_iff.2 (Metric.mem_ball_self hr)) hf (fun y _ => by simp) hO
    isOpen_empty (fun s y hy => hy.1.elim) (fun s _ => subsingleton_singleton.injOn _) hder
    (by rintro s - _ rfl; simpa [hφ0] using h0O)
  refine ⟨Θ, hΘ, hA (LinearMap.ker Complex.imLm) (hpos Complex.imCLM Complex.I
      (fun y hy => (hB y hy).2.2) (fun y => ?_) Complex.I_im him), hA (LinearMap.ker Complex.reLm)
      (hpos Complex.reCLM 1 (fun y hy => (hB y hy).2.1) (fun y => ?_) Complex.one_re hre), ?_⟩
  · have h : y - Complex.imCLM y • Complex.I = (y.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [h, Complex.norm_real]
    exact Complex.abs_re_le_norm y
  · have h : y - Complex.reCLM y • (1 : ℂ) = y.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact Complex.abs_im_le_norm y
  · rw [nhdsSet_singleton] at hag
    filter_upwards [hag] with y hy
    rw [hy 1, hτ]
    simp

/-- **Germs that keep the axes** are up to a half turn the ends of isotopies that keep them. -/
theorem exists_supportedFamily_turn {φ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W)
    (hφ : ContDiffOn ℝ ∞ φ W) (him : ∀ y ∈ W, (φ y).im = 0 ↔ y.im = 0)
    (hre : ∀ y ∈ W, (φ y).re = 0 ↔ y.re = 0) (hdet : 0 < (fderiv ℝ φ 0).det) (hO : IsOpen O)
    (h0O : (0 : ℂ) ∈ O) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧
      (∀ t x, (Θ t x).im = 0 ↔ x.im = 0) ∧ (∀ t x, (Θ t x).re = 0 ↔ x.re = 0) ∧
        ∀ᶠ y in 𝓝 0, Θ 1 y = φ (σ * y) := by
  have hd : DifferentiableAt ℝ φ 0 := (hφ.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)
  rw [det_eq_complexCross', complexCross', im_fderiv_one_eq_zero hd (hW.mem_nhds h0) him, zero_mul,
    sub_zero] at hdet
  rcases mul_pos_iff.1 hdet with ⟨h1, hI⟩ | ⟨h1, hI⟩
  · obtain ⟨Θ, hΘ, h2, h3, h4⟩ := exists_supportedFamily_axes hW h0 hφ him hre h1 hI hO h0O
    exact ⟨1, Or.inl rfl, Θ, hΘ, h2, h3, by simpa using h4⟩
  · have hd' : HasFDerivAt (fun y => φ (-y))
        ((fderiv ℝ φ 0).comp (-ContinuousLinearMap.id ℝ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (g := φ) (by rw [neg_zero]; exact hd.hasFDerivAt)
        (hasFDerivAt_id (0 : ℂ)).neg
    obtain ⟨Θ, hΘ, h2, h3, h4⟩ := exists_supportedFamily_axes (φ := fun y => φ (-y))
      (W := Neg.neg ⁻¹' W) (hW.preimage continuous_neg) (by simpa using h0)
      (hφ.comp contDiff_neg.contDiffOn fun _ h => h) (fun y hy => by simpa using him _ hy)
      (fun y hy => by simpa using hre _ hy) (by rw [hd'.fderiv]; simpa using h1)
      (by rw [hd'.fderiv]; simpa using hI) hO h0O
    exact ⟨-1, Or.inr rfl, Θ, hΘ, h2, h3, by simpa using h4⟩

/-- **Germs along an interval.**  A map near an open interval of the real axis that keeps the
interval and its sides, and is the identity near the ends, is near the interval the end of an
isotopy with support near a compact part of it. -/
theorem exists_supportedFamily_edge {φ : ℂ → ℂ} {W O : Set ℂ} {a b ε : ℝ} (hab : a < b)
    (hW : IsOpen W) (hI : ∀ x ∈ Ioo a b, (x : ℂ) ∈ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hinj : InjOn φ W) (him : ∀ x ∈ Ioo a b, (φ x).im = 0)
    (hdet : ∀ x ∈ Ioo a b, 0 < (fderiv ℝ φ x).det) (hε : 0 < ε)
    (hends : ∀ y ∈ W, dist y a < ε ∨ dist y b < ε → φ y = y) (hO : IsOpen O)
    (hIO : ∀ x ∈ Ioo a b, (x : ℂ) ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (O ∩ {y | y.re ∈ Ioo a b}) Θ ∧
      ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝 (x : ℂ), Θ 1 y = φ y := by
  have hd : ∀ y ∈ W, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨η, hη, hηε, hηb⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η < ε ∧ 4 * η < b - a :=
    ⟨min ε (b - a) / 8, by have := sub_pos.2 hab; positivity,
      by linarith [min_le_left ε (b - a)], by linarith [min_le_right ε (b - a), sub_pos.2 hab]⟩
  -- the map grows along the interval
  set g : ℝ → ℝ := fun x => (φ x).re
  have hφg : ∀ x ∈ Ioo a b, φ x = g x := fun x hx => Complex.ext rfl (him x hx)
  have hgd : ∀ x ∈ Ioo a b, HasDerivAt g (fderiv ℝ φ x 1).re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (((hd x (hI x hx)).hasFDerivAt).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt)
  have hga : ∀ x ∈ Ioo a b, x < a + ε → g x = x := fun x hx h => by
    show (φ x).re = x
    rw [hends x (hI x hx) (Or.inl ?_), Complex.ofReal_re]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith⟩
  have hgb : ∀ x ∈ Ioo a b, b - ε < x → g x = x := fun x hx h => by
    show (φ x).re = x
    rw [hends x (hI x hx) (Or.inr ?_), Complex.ofReal_re]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith [hx.2]⟩
  have hmono : StrictMonoOn g (Ioo a b) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Ioo hab
      (fun x hx => (hgd x hx).continuousAt.continuousWithinAt) fun x hx y hy h => ?_).resolve_right
        fun h => ?_
    · exact_mod_cast hinj (hI x hx) (hI y hy) (by rw [hφg x hx, hφg y hy, h])
    · have m1 : a + η ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have m2 : a + 2 * η ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have := h m1 m2 (by linarith)
      rw [hga _ m1 (by linarith), hga _ m2 (by linarith)] at this
      linarith
  have hder1 : ∀ x ∈ Ioo a b, (fderiv ℝ φ x 1).im = 0 := fun x hx => by
    have h : HasDerivAt (fun t : ℝ => (φ t).im) (fderiv ℝ φ x 1).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        (((hd x (hI x hx)).hasFDerivAt).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt)
    refine h.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using him t ht
  have hder2 : ∀ x ∈ Ioo a b, 0 < (fderiv ℝ φ x 1).re ∧ 0 < (fderiv ℝ φ x Complex.I).im :=
    fun x hx => by
    have h1 : 0 ≤ (fderiv ℝ φ x 1).re := by
      rw [← (hgd x hx).deriv, ← derivWithin_of_isOpen isOpen_Ioo hx]
      exact hmono.monotoneOn.derivWithin_nonneg
    have h2 := hdet x hx
    rw [det_eq_complexCross', complexCross', hder1 x hx, zero_mul, sub_zero] at h2
    have h3 := h1.lt_of_ne fun h => by rw [← h, zero_mul] at h2; exact h2.false
    exact ⟨h3, pos_of_mul_pos_right h2 h1⟩
  -- the interpolation and its extension
  have hval : ∀ s, ∀ x ∈ Ioo a b, (x : ℂ) + s • (φ x - x) = ((x + s * (g x - x) : ℝ) : ℂ) :=
    fun s x hx => by
      rw [hφg x hx]
      push_cast
      rw [Complex.real_smul]
  have hmonos : ∀ s ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => x + s * (g x - x)) (Ioo a b) := by
    intro s hs x hx y hy hxy
    have h := hmono hx hy hxy
    show x + s * (g x - x) < y + s * (g y - y)
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hxy.le), mul_pos h0 (sub_pos.2 h)]
  have hη2 : ∀ x ∈ Ioo a b, x < a + 2 * η ∨ b - 2 * η < x → g x = x := fun x hx h =>
    h.elim (fun h => hga x hx (by linarith)) fun h => hgb x hx (by linarith)
  have hsub : ∀ x : ℝ, x ∈ Icc (a + η / 2) (b - η / 2) → x ∈ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (a + η / 2) (b - η / 2)
  set V : Set ℂ := Metric.ball (a : ℂ) (2 * η) ∪ Metric.ball (b : ℂ) (2 * η)
  have hfix : ∀ s : ℝ, ∀ y ∈ V ∩ W, y + s • (φ y - y) = y := fun s y hy => by
    rw [hends y hy.2 (hy.1.imp (fun h => ?_) fun h => ?_), sub_self, smul_zero, add_zero] <;>
      exact (Metric.mem_ball.1 h).trans hηε
  have hinjs : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun y => y + s • (φ y - y)) K := by
    rintro s hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp only [hval s x (hsub x hx), hval s y (hsub y hy)] at h
    exact congrArg _ ((hmonos s hs).injOn (hsub x hx) (hsub y hy) (Complex.ofReal_injective h))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Bijective (fderiv ℝ (fun y => y + s • (φ y - y)) y) := by
    rintro s hs _ ⟨x, hx, rfl⟩
    exact bijective_fderiv_interpolation (hd x (hI x (hsub x hx))) hs (hder1 x (hsub x hx))
      (hder2 x (hsub x hx)).1 (hder2 x (hsub x hx)).2
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      y + s • (φ y - y) ∈ O ∩ {y | y.re ∈ Ioo (a + η) (b - η)} ∨ y ∈ V := by
    rintro s hs _ ⟨x, hx, rfl⟩
    have hx' := hsub x hx
    rcases lt_or_ge x (a + 2 * η) with h1 | h1
    · refine Or.inr (Or.inl ?_)
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx'.1], by linarith⟩
    rcases lt_or_ge (b - 2 * η) x with h2 | h2
    · refine Or.inr (Or.inr ?_)
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith [hx'.2]⟩
    · left
      have m1 : a + η ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have m2 : b - η ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have e1 := hmonos s hs m1 hx' (by linarith)
      have e2 := hmonos s hs hx' m2 (by linarith)
      simp only [hη2 _ m1 (Or.inl (by linarith)), hη2 _ m2 (Or.inr (by linarith)), sub_self,
        mul_zero, add_zero] at e1 e2
      rw [hval s x hx']
      exact ⟨hIO _ ⟨by linarith, by linarith⟩, by simpa using e1, by simpa using e2⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_Icc.image Complex.continuous_ofReal) hW
    (image_subset_iff.2 fun x hx => hI x (hsub x hx))
    (contDiffOn_snd.add (contDiffOn_fst.smul ((hφ.comp contDiffOn_snd
      fun p hp => hp.2).sub contDiffOn_snd))) (fun y _ => by simp)
    (hO.inter (isOpen_Ioo.preimage Complex.continuous_re))
    (Metric.isOpen_ball.union Metric.isOpen_ball) hfix hinjs hder hmaps
  refine ⟨Θ, hΘ.mono (inter_subset_inter_right _ fun y hy => ?_), fun x hx => ?_⟩
  · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  by_cases hxK : x ∈ Icc (a + η / 2) (b - η / 2)
  · filter_upwards [hag.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hxK))] with y hy
    rw [hy 1, hτ, one_smul, add_sub_cancel]
  · have hout : x < a + η / 2 ∨ b - η / 2 < x := by
      by_contra! h
      exact hxK ⟨h.1, h.2⟩
    have hN : {y : ℂ | y.re < a + η ∨ b - η < y.re} ∈ 𝓝 (x : ℂ) :=
      ((isOpen_lt Complex.continuous_re continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
        (hout.imp (fun h => by show x < a + η; linarith) fun h => by show b - η < x; linarith)
    have hB : V ∈ 𝓝 (x : ℂ) := by
      refine (Metric.isOpen_ball.union Metric.isOpen_ball).mem_nhds (hout.imp (fun h => ?_)
        fun h => ?_) <;> rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]
      · exact ⟨by linarith [hx.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hx.2]⟩
    filter_upwards [hN, hB, hW.mem_nhds (hI x hx)] with y hy hyV hyW
    have h1 := hfix 1 y ⟨hyV, hyW⟩
    rw [one_smul, add_sub_cancel] at h1
    rw [h1]
    exact hΘ.eq_of_notMem 1 fun h => by rcases hy with hy | hy <;> linarith [h.2.1, h.2.2]

end FurtherProofs.FloerNaturality

end
