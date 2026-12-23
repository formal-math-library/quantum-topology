/-
Shifted conormals whose normal planes slide in themselves.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.TurnedConormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sliding the normal planes

The points of a shifted conormal are moved in its normal planes, in the direction of the first
vector of the frame.  When they are moved by `sin (t / 2)` over the point `t` of the knot, the torus
comes close to its first position with all derivatives, but it does not close up.  When they are
moved by half the sine of the first coordinate, it closes up and comes close to its first position,
but its derivatives do not.

## Main results

* `SkeinCount.displacedTorus_slide_facts`: the moved conormals are Lagrangian.
* `SkeinCount.exists_norm_halfTurn_le`, `SkeinCount.not_isProperSolidTorus_halfTurn`: the first
  example.
* `SkeinCount.isProperSolidTorus_wave`, `SkeinCount.norm_wave_le`,
  `SkeinCount.not_norm_wave_le`: the second example.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Real Set
open scoped ContDiff Topology

noncomputable section

namespace ConifoldTransition

/-- A Lagrangian immersion stays one after a local diffeomorphism of its source. -/
theorem IsLagrangianImmersion.comp_bijective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : V → Set V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V} (h : IsLagrangianImmersion P η i)
    {Φ : ℝ × ℂ → ℝ × ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ x, Function.Bijective (fderiv ℝ Φ x)) :
    IsLagrangianImmersion P η fun x => i (Φ x) := by
  have hd (x) : fderiv ℝ (fun x => i (Φ x)) x = (fderiv ℝ i (Φ x)).comp (fderiv ℝ Φ x) :=
    fderiv_comp x (h.1.differentiable (by simp) _) (hΦ.differentiable (by simp) _)
  refine ⟨h.1.comp hΦ, fun x => ?_⟩
  rw [hd]
  refine ⟨(h.2 _).1.comp (hb x).1, fun w => ?_⟩
  rw [show range ((fderiv ℝ i (Φ x)).comp (fderiv ℝ Φ x)) = range (fderiv ℝ i (Φ x)) from
    (hb x).2.range_comp _, ← (h.2 _).2]
  exact and_congr_right fun _ => ((hb x).2.forall (p := fun u =>
    η (i (Φ x)) ![fderiv ℝ i (Φ x) u, w] = 0)).symm

end ConifoldTransition

namespace SkeinCount

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- A shifted conormal that slides in its normal planes is Lagrangian and avoids the sphere. -/
theorem displacedTorus_slide_facts (hF : IsKnotFrame γ T N N') {c : ℝ} (hc : c ≠ 0) {f : ℝ × ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ x, 0 < 1 + fderiv ℝ f x (0, 1)) (u : ℝ) :
    (∀ x, displacedTorus γ T N N' c (x.1, x.2 + (f x : ℂ)) ∈ cotangentSphere ∧
        (displacedTorus γ T N N' c (x.1, x.2 + (f x : ℂ))).2 ≠ 0) ∧
      IsLagrangianImmersion cotangentSphereTangent
        (canonicalForm + u • conifoldDiscrepancy (standardForm 0))
        fun x => displacedTorus γ T N N' c (x.1, x.2 + (f x : ℂ)) := by
  obtain ⟨-, h1, h2⟩ := covectorMap_displacedTorus_facts hF hc (.refl ℝ _) u
  let Φ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, x.2 + (f x : ℂ))
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp hf))
  have hd (x v) : fderiv ℝ Φ x v = (v.1, v.2 + (fderiv ℝ f x v : ℂ)) := by
    have h3 : HasFDerivAt Φ _ x := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
      (Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt))
    rw [h3.fderiv]
    rfl
  refine ⟨fun x => h1 (Φ x), h2.comp_bijective hΦ fun x => ?_⟩
  have hi : Function.Injective (fderiv ℝ Φ x) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [hd] at hv
    obtain ⟨h3, h4⟩ := Prod.mk.inj hv
    obtain ⟨h5, h6⟩ := Complex.ext_iff.1 h4
    have h7 : v = v.2.re • (0, 1) := by
      refine Prod.ext (by simpa using h3) (Complex.ext (by simp) ?_)
      simpa using h6
    have h8 : v.2.re * (1 + fderiv ℝ f x (0, 1)) = 0 := by
      have h9 : fderiv ℝ f x v = v.2.re * fderiv ℝ f x (0, 1) := by
        conv_lhs => rw [h7]
        rw [map_smul, smul_eq_mul]
      rw [h9] at h5
      simpa [mul_add] using h5
    rw [h7, (mul_eq_zero.1 h8).resolve_right (h x).ne', zero_smul]
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Φ x : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hi⟩

/-- The distance that the normal planes have moved, at the end. -/
theorem liouvilleFlow_slide (c a t : ℝ) (v : ℂ) (s : ℝ) :
    liouvilleFlow s
        (displacedTorus γ T N N' c (t, v + (a : ℂ)) - displacedTorus γ T N N' c (t, v)) =
      exp s • ((0 : EuclideanSpace ℝ (Fin 4)), a • N t) := by
  simp only [liouvilleFlow, displacedTorus]
  refine Prod.ext (by simp) ?_
  simp
  module

/-- A torus whose normal planes slide by `sin (t / 2)` comes close to its first position, with all
derivatives. -/
theorem exists_norm_halfTurn_le (hF : IsKnotFrame γ T N N') (c : ℝ) :
    ∃ C : ℕ → ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k (θ φ s : ℝ),
      ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I) +
            ((u * sin (x.1 / 2) : ℝ) : ℂ)) -
          displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤
        C k * exp (-s) := by
  let ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _
  let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => (0, sin x.1 • N (2 * x.1))
  have hG : ContDiff ℝ ∞ G := contDiff_const.prodMk ((contDiff_sin.comp contDiff_fst).smul
    (hF.contDiff_normal₁.comp (contDiff_const.mul contDiff_fst)))
  have hGb (k : ℕ) : DerivBoundOn k (fun _ => 1) G univ := derivBoundOn_of_periodic hG
    (fun x => by
      have h : N (2 * (x.1 + 2 * π)) = N (2 * x.1) := by
        rw [mul_add, two_mul (2 * π), ← add_assoc, hF.periodic_normal₁, hF.periodic_normal₁]
      simp [G, h]) (fun x => by simp [G]) (fun t x => by simp [G]) k
  have hb (k : ℕ) : DerivBoundOn k (fun x : ℝ × ℝ × ℝ => exp (ℓ x) * 1)
      (fun x => exp (ℓ x) • G (L x)) univ :=
    (DerivBoundOn.exp_clm ℓ k univ).bilinear isOpen_univ subset_rfl
      (ContinuousLinearMap.lsmul ℝ ℝ) ℓ.contDiff.exp.contDiffOn (hG.comp L.contDiff).contDiffOn
      (fun x _ => (exp_pos _).le) (fun _ _ => zero_le_one)
      ((hGb k).comp isOpen_univ subset_rfl isOpen_univ subset_rfl hG.contDiffOn
        L.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _) (fun _ _ => zero_le_one) (K := 1)
        (fun _ _ => by simp) (DerivBoundOn.fderiv_clm L univ))
  choose E hE0 hE using fun k => (hb k).exists_le fun _ _ => by positivity
  refine ⟨E, fun u hu k θ φ s => ?_⟩
  have he : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I) +
            ((u * sin (x.1 / 2) : ℝ) : ℂ)) -
          displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) =
      u • fun x => exp (ℓ x) • G (L x) := funext fun x => by
    rw [liouvilleFlow_slide]
    simp [ℓ, L, G, smul_smul, div_eq_inv_mul, mul_comm, mul_left_comm]
  have hs : ContDiff ℝ ∞ fun x => exp (ℓ x) • G (L x) :=
    ℓ.contDiff.exp.smul (hG.comp L.contDiff)
  rw [he, iteratedFDeriv_const_smul_apply (hs.of_le (mod_cast le_top)).contDiffAt, norm_smul,
    norm_eq_abs, abs_of_nonneg hu.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans ((hE k k le_rfl _ trivial).trans_eq ?_)
  simp [ℓ]

/-- A torus whose normal planes slide by `sin (t / 2)` does not close up. -/
theorem not_isProperSolidTorus_halfTurn (hF : IsKnotFrame γ T N N') (c : ℝ) :
    ¬ IsProperSolidTorus fun x : ℝ × ℂ =>
      displacedTorus γ T N N' c (x.1, x.2 + (sin (x.1 / 2) : ℝ)) := fun h => by
  have h1 := congrArg Prod.snd (h.2.1 π 0)
  have h2 : sin ((π + 2 * π) / 2) = -1 := by
    rw [show (π + 2 * π) / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  simp only [displacedTorus, h2, sin_pi_div_two, hF.periodic_tangent π, hF.periodic_normal₁ π,
    hF.periodic_normal₂ π] at h1
  have h3 : N π = 0 := by
    have h4 : (2 : ℝ) • N π = 0 := by
      have h5 := sub_eq_zero.2 h1
      simp only [zero_add, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at h5
      rw [← neg_eq_zero, ← h5]
      module
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  exact (hF.orthonormal π).ne_zero 2 h3

theorem contDiff_wave (u : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℂ => u * (sin x.2.re / 2) :=
  contDiff_const.mul ((contDiff_sin.comp (Complex.reCLM.contDiff.comp contDiff_snd)).div_const 2)

theorem fderiv_wave_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ × ℂ) :
    0 < 1 + fderiv ℝ (fun x : ℝ × ℂ => u * (sin x.2.re / 2)) x (0, 1) := by
  have h : HasFDerivAt (fun x : ℝ × ℂ => x.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    Complex.reCLM.hasFDerivAt.comp x hasFDerivAt_snd
  simp only [div_eq_mul_inv]
  rw [((h.sin.mul_const (2 : ℝ)⁻¹).const_mul u).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.one_re, smul_eq_mul]
  nlinarith [neg_one_le_cos x.2.re, hu.1, hu.2]

/-- A torus that is waved in its normal planes is a proper solid torus. -/
theorem isProperSolidTorus_wave (hF : IsKnotFrame γ T N N') {c : ℝ} (hc : c ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsProperSolidTorus fun x : ℝ × ℂ =>
      displacedTorus γ T N N' c (x.1, x.2 + ((u * (sin x.2.re / 2) : ℝ) : ℂ)) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hF.displacedTorus_isProperSolidTorus c
  obtain ⟨h6, h7⟩ := (displacedTorus_slide_facts hF hc (contDiff_wave u) (fderiv_wave_pos hu) 0).2
  refine ⟨h6, fun t v => h2 t _, fun x => (h7 x).1, fun x y hxy => ?_, fun r => ?_⟩
  · obtain ⟨h8, h9⟩ := h4 _ _ hxy
    obtain ⟨h10, h11⟩ := Complex.ext_iff.1 h8
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero] at h10 h11
    refine ⟨Complex.ext ?_ h11, h9⟩
    have h12 := abs_sin_sub_sin_le x.2.re y.2.re
    have h13 : |x.2.re - y.2.re| = u / 2 * |sin x.2.re - sin y.2.re| := by
      rw [← abs_of_nonneg (by linarith [hu.1] : 0 ≤ u / 2), ← abs_mul, abs_sub_comm]
      exact congrArg _ (by linarith)
    have h14 : |x.2.re - y.2.re| ≤ 0 := by nlinarith [hu.2, abs_nonneg (sin x.2.re - sin y.2.re)]
    linarith [abs_nonpos_iff.1 h14]
  · obtain ⟨R, hR⟩ := (h5 r).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R + 1, fun x hx => ?_⟩
    have h8 := hR (x.1, x.2 + ((u * (sin x.2.re / 2) : ℝ) : ℂ)) hx
    have h9 : ‖((u * (sin x.2.re / 2) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, norm_mul, norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg hu.1]
      have := abs_sin_le_one x.2.re
      have := abs_nonneg (sin x.2.re)
      norm_num
      nlinarith [hu.1, hu.2]
    have h10 := norm_le_norm_add_norm_sub' x.2 (x.2 + ((u * (sin x.2.re / 2) : ℝ) : ℂ))
    rw [Prod.norm_def] at h8 ⊢
    rw [sub_add_cancel_left, norm_neg] at h10
    exact max_le ((le_max_left _ _).trans (h8.trans (by linarith)))
      (h10.trans (add_le_add ((le_max_right _ _).trans h8) h9))

/-- A torus that is waved in its normal planes comes close to its first position. -/
theorem norm_wave_le (hF : IsKnotFrame γ T N N') (c : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (θ φ s : ℝ) : ‖iteratedFDeriv ℝ 0 (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
      (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I) +
          ((u * (sin (Complex.exp (x.2.2 + x.2.1 * Complex.I)).re / 2) : ℝ) : ℂ)) -
        displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤
      exp (-s) := by
  rw [norm_iteratedFDeriv_zero, liouvilleFlow_slide, norm_smul, norm_eq_abs, abs_exp]
  refine mul_le_of_le_one_right (exp_pos _).le ?_
  rw [Prod.norm_def, norm_zero, norm_smul, show ‖N θ‖ = 1 from (hF.orthonormal θ).1 2, mul_one,
    norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hu.1]
  have h1 := abs_sin_le_one (Complex.exp (s + φ * Complex.I)).re
  have h2 := abs_nonneg (sin (Complex.exp (s + φ * Complex.I)).re)
  refine max_le zero_le_one ?_
  norm_num
  nlinarith [hu.1, hu.2]

/-- The derivatives of a torus that is waved in its normal planes do not come close to those of its
first position. -/
theorem not_norm_wave_le (hF : IsKnotFrame γ T N N') (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ¬ ∀ s : ℝ, 0 ≤ s → ‖iteratedFDeriv ℝ 1 (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
      (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I) +
          ((sin (Complex.exp (x.2.2 + x.2.1 * Complex.I)).re / 2 : ℝ) : ℂ)) -
        displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (0, 0, s)‖ ≤
      C * exp (-δ * s) := fun h => by
  let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    exp (-x.2.2) • (0, (sin (Complex.exp (x.2.2 + x.2.1 * Complex.I)).re / 2) • N x.1)
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => Complex.exp (x.2.2 + x.2.1 * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp
    exact contDiff_snd.snd.neg.exp.smul (contDiff_const.prodMk
      (((contDiff_sin.comp (Complex.reCLM.contDiff.comp h1)).div_const 2).smul
        (hF.contDiff_normal₁.comp contDiff_fst)))
  have key (s : ℝ) (hs : 0 ≤ s) (h1 : sin (exp s) = 0) (h2 : cos (exp s) = 1) :
      1 / 2 ≤ C * exp (-δ * s) := by
    have h3 : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) (0, 0, 1) s :=
      (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
    have h4 := ((hG.differentiable (by simp) (0, 0, s)).hasFDerivAt).comp_hasDerivAt s h3
    have h5 : HasDerivAt (fun s : ℝ => exp (-s) * (sin (exp s) / 2)) (1 / 2) s := by
      refine ((hasDerivAt_neg s).exp.mul
        (((hasDerivAt_sin (exp s)).comp s (Real.hasDerivAt_exp s)).div_const 2)).congr_deriv ?_
      rw [Function.comp_apply, h1, h2, exp_neg]
      field_simp
      simp
    have h6 : HasDerivAt (G ∘ fun s : ℝ => ((0 : ℝ), (0 : ℝ), s))
        ((0 : EuclideanSpace ℝ (Fin 4)), (1 / 2 : ℝ) • N 0) s := by
      refine ((hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 4))).prodMk
        (h5.smul_const (N 0))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have h7 : (Complex.exp s).re = exp s := by rw [← Complex.ofReal_exp, Complex.ofReal_re]
      simp [G, h7, smul_smul]
    have h7 := (fderiv ℝ G (0, 0, s)).le_opNorm (0, 0, 1)
    rw [h4.unique h6, Prod.norm_def, norm_zero, norm_smul,
      show ‖N 0‖ = 1 from (hF.orthonormal 0).1 2] at h7
    have h8 := h s hs
    rw [show (fun x : ℝ × ℝ × ℝ => _) = G from funext fun x => liouvilleFlow_slide _ _ _ _ _,
      ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h8
    refine le_trans ?_ h8
    simpa [Prod.norm_def] using h7
  have h1 : Tendsto (fun n : ℕ => log ((n + 1 : ℕ) * (2 * π))) atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const two_pi_pos)
  have h2 : Tendsto (fun s : ℝ => C * exp (-δ * s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul C
  refine absurd (ge_of_tendsto' (h2.comp h1) fun n => key _ ?_ ?_ ?_)
    (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0)
  · refine log_nonneg ?_
    have h3 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [two_le_pi]
  · rw [exp_log (by positivity)]
    simpa [mul_assoc] using sin_nat_mul_pi ((n + 1) * 2)
  · rw [exp_log (by positivity)]
    exact cos_nat_mul_two_pi _

end SkeinCount
