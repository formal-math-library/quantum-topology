/-
The angle of a page function made the angle of the disc in a tube of the knot.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.PageFunction
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CutArgument
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.DiscTurn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The angle of a page in a tube

Let `g` be a page function of a surface that meets a tube of the knot in the points with real and
not negative disc coordinate.  Near the knot the angle of `g` is changed to that of the disc
coordinate, without changing the page.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_pageAngle`
-/

open Set Filter Metric Knot
open FarFloer.FibredDetection (IsPageFunction)
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {F : Set M} {g : M → ℂ}

/-- A smooth function read in a tube. -/
theorem contDiff_comp_tube (T : Tube K) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) :
    ContDiff ℝ ∞ (g ∘ T 0) :=
  (hg.comp (T.contMDiff_self 0)).contDiff

/-- The differential of a function read in a tube. -/
theorem fderiv_comp_tube (T : Tube K) {p : ℝ × ℂ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g (T 0 p)) (v : ℝ × ℂ) :
    fderiv ℝ (g ∘ T 0) p v =
      mvfderiv (𝓡 3) g (T 0 p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply p hg ((T.contMDiff_self 0 p).mdifferentiableAt (by simp)) v

/-- A surjective real linear map of the plane has a determinant that is not zero. -/
theorem im_conj_map_ne_zero {D : ℂ →L[ℝ] ℂ} (hD : Function.Surjective D) :
    (conj (D 1) * D Complex.I).im ≠ 0 := fun h0 => by
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective (f := (D : ℂ →ₗ[ℝ] ℂ))).2 hD
  have ha : (Complex.normSq (D 1) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Complex.normSq_eq_zero.ne]
    exact fun h => one_ne_zero (hinj (h.trans (map_zero D).symm))
  set r : ℝ := (conj (D 1) * D Complex.I).re / Complex.normSq (D 1) with hr
  have h1 : D Complex.I = D (r • 1) := by
    have h2 : conj (D 1) * D Complex.I = ((conj (D 1) * D Complex.I).re : ℂ) :=
      Complex.ext rfl (by rw [h0, Complex.ofReal_im])
    rw [map_smul, Complex.real_smul, hr, Complex.ofReal_div, ← h2, div_mul_eq_mul_div,
      eq_div_iff ha, ← Complex.mul_conj]
    ring
  simpa using congrArg Complex.im (hinj h1)

/-- One of a page function and its conjugate turns with the disc of a given tube. -/
theorem exists_isPageFunction_turn_pos (hg : IsPageFunction K F g) (T : Tube K) :
    ∃ g', IsPageFunction K F g' ∧ ∀ t : ℝ, 0 < (conj (fderiv ℝ (g' ∘ T 0) (t, 0) (0, 1)) *
      fderiv ℝ (g' ∘ T 0) (t, 0) (0, Complex.I)).im := by
  have hcore : ∀ t, T 0 (t, 0) ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, t, (T.core 0 t).symm⟩
  let d : (M → ℂ) → ℝ → ℝ := fun g t => (conj (fderiv ℝ (g ∘ T 0) (t, 0) (0, 1)) *
    fderiv ℝ (g ∘ T 0) (t, 0) (0, Complex.I)).im
  have hne : ∀ t, d g t ≠ 0 := fun t => by
    have hs := contDiff_comp_tube T hg.contMDiff
    refine im_conj_map_ne_zero (D := (fderiv ℝ (g ∘ T 0) (t, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) fun z => ?_
    obtain ⟨v, hv⟩ := hg.surjective _ (hcore t) z
    obtain ⟨⟨a, b⟩, rfl⟩ := (T.mfderiv_self_bijective 0 (t, 0)).2 v
    refine ⟨b, ?_⟩
    rw [← fderiv_comp_tube T ((hg.contMDiff _).mdifferentiableAt (by simp))] at hv
    have h0 : fderiv ℝ (g ∘ T 0) (t, 0) (a, 0) = 0 := by
      have hp : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
      have h1 : HasDerivAt (fun s : ℝ => (g ∘ T 0) (s, 0)) (fderiv ℝ (g ∘ T 0) (t, 0) (1, 0)) t :=
        (hs.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t hp
      have h2 : (fun s : ℝ => (g ∘ T 0) (s, 0)) = fun _ => 0 :=
        funext fun s => (hg.eq_zero_iff _).2 (hcore s)
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const t 0)
      rw [show ((a, 0) : ℝ × ℂ) = a • (1, 0) by simp, map_smul, h3, smul_zero]
    rw [show ((a, b) : ℝ × ℂ) = (a, 0) + (0, b) by simp, map_add, h0, zero_add] at hv
    exact hv
  have hcont : Continuous (d g) := by
    have hc := (contDiff_comp_tube T hg.contMDiff).continuous_fderiv (by simp)
    have hc' : ∀ v : ℝ × ℂ, Continuous fun t : ℝ => fderiv ℝ (g ∘ T 0) (t, 0) v := fun v =>
      (hc.comp (by fun_prop)).clm_apply continuous_const
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp (hc' _)).mul (hc' _))
  by_cases h0 : 0 < d g 0
  · refine ⟨g, hg, fun t => ?_⟩
    by_contra! ht
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, ht⟩ ⟨0, h0.le⟩
    exact hne s hs
  · refine ⟨_, hg.conjugate, fun t => ?_⟩
    have ht : d g t < 0 := by
      by_contra! ht
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, not_lt.1 h0⟩ ⟨t, ht⟩
      exact hne s hs
    have hfd : ∀ v, fderiv ℝ ((fun x => conj (g x)) ∘ T 0) (t, 0) v =
        conj (fderiv ℝ (g ∘ T 0) (t, 0) v) := fun v => by
      have h1 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (t, (0 : ℂ))
        ((contDiff_comp_tube T hg.contMDiff).differentiable (by simp) (t, 0)).hasFDerivAt
      exact congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A v) h1.fderiv
    rw [hfd, hfd, ← map_mul, Complex.conj_im]
    exact neg_pos.2 ht

/-- If the angle of a curve grows and differs from the parameter by `ψ`, then `ψ` grows at a speed
below one. -/
theorem deriv_lt_one {η : ℝ → ℂ} {ψ : ℝ → ℝ} {η' w : ℂ} {d : ℝ} (hη : HasDerivAt η η' 0)
    (hψ : HasDerivAt ψ d 0) (hpos : 0 < (conj (η 0) * η').im)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ r : ℝ, η s = r * (w * Complex.exp ((s - ψ s : ℝ) * Complex.I))) :
    d < 1 := by
  set e : ℝ → ℂ := fun s => Complex.exp ((-(s - ψ s) : ℝ) * Complex.I) with he
  have hed : HasDerivAt e (e 0 * (((-(1 - d) : ℝ) : ℂ) * Complex.I)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).sub hψ).neg.ofReal_comp).mul_const Complex.I).cexp
  have hκ := ((hed.mul hη).const_mul (conj w))
  have hee : ∀ s, e s * Complex.exp ((s - ψ s : ℝ) * Complex.I) = 1 := fun s => by
    rw [he, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  have hκr : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ r : ℝ, conj w * (e s * η s) = r := by
    filter_upwards [h] with s ⟨r, hr⟩
    refine ⟨r * Complex.normSq w, ?_⟩
    rw [hr, Complex.ofReal_mul, ← Complex.mul_conj]
    linear_combination (r * w * conj w) * hee s
  have him : (conj w * (e 0 * (((-(1 - d) : ℝ) : ℂ) * Complex.I) * η 0 + e 0 * η')).im = 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hκ).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hκr] with s ⟨r, hr⟩
    exact (congrArg Complex.im hr).trans (Complex.ofReal_im r)
  obtain ⟨r, hr⟩ := hκr.self_of_nhds
  have hen : conj (e 0) * e 0 = 1 := by
    rw [Complex.conj_mul', he, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hprod : (r : ℂ) * (conj w * (e 0 * (((-(1 - d) : ℝ) : ℂ) * Complex.I) * η 0 + e 0 * η')) =
      Complex.normSq w * (conj (η 0) * η') -
        ((Complex.normSq w * Complex.normSq (η 0) * (1 - d) : ℝ) : ℂ) * Complex.I := by
    have hr' : (r : ℂ) = w * (conj (e 0) * conj (η 0)) := by
      rw [← Complex.conj_ofReal, ← hr]
      simp
    rw [hr']
    push_cast
    rw [← Complex.mul_conj w, ← Complex.mul_conj (η 0)]
    linear_combination (w * conj w * conj (η 0) * (η' - (1 - d) * Complex.I * η 0)) * hen
  have h3 := congrArg Complex.im hprod
  rw [Complex.im_ofReal_mul, him, mul_zero, Complex.sub_im, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_im, mul_one] at h3
  have hw : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h0 => by
    obtain ⟨r', hr'⟩ := h.self_of_nhds
    rw [h0, zero_mul, mul_zero] at hr'
    simp [hr'] at hpos
  by_contra! hd
  nlinarith [mul_pos hw hpos, mul_nonneg (mul_nonneg hw.le (Complex.normSq_nonneg (η 0)))
    (sub_nonneg.2 hd)]

/-- The direction of a complex function that is not zero is smooth. -/
theorem contDiffAt_direction {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) u :=
  ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul contDiffAt_id

variable [T2Space M]

/-- **The angle of a page normalised in a tube.**  If a surface with a page function meets the
solid torus of a tube in the points with real and not negative disc coordinate, then off the knot
it is the level over one of a smooth map of modulus one with regular angle that, near the knot, is
the direction of the disc coordinate. -/
theorem exists_pageAngle (hg : IsPageFunction K F g) (T : Tube K)
    (hF : F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (univ ×ˢ Icc 0 1)) :
    ∃ (P : M → ℂ) (c : ℝ), 0 < c ∧
      (∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P x ∧ ‖P x‖ = 1 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x ≠ 0) ∧
      (∀ t (w : ℂ), w ≠ 0 → ‖w‖ < c → P (T 0 (t, w)) = w / (‖w‖ : ℂ)) ∧
      ∀ x ∉ K.carrier, P x = 1 ↔ x ∈ F := by
  obtain ⟨g, hg, hturn⟩ := exists_isPageFunction_turn_pos hg T
  have hs := contDiff_comp_tube T hg.contMDiff
  set h : ℝ × ℂ → ℂ := g ∘ T 0 with hh
  have hcar : ∀ p, T 0 p ∈ K.carrier ↔ p.2 = 0 := fun p => by
    constructor
    · intro hp
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
      rw [← T.core] at ht
      exact (T.injective (s := t) (t := p.1) ht).2.1.symm
    · intro hp
      refine mem_iUnion.2 ⟨0, p.1, ?_⟩
      rw [← T.core, ← hp]
  have h0 : ∀ t, h (t, 0) = 0 := fun t => (hg.eq_zero_iff _).2 ((hcar (t, 0)).2 rfl)
  have hne : ∀ q : ℝ × ℂ, q.2 ≠ 0 → h q ≠ 0 := fun q hq hz =>
    hq ((hcar q).1 ((hg.eq_zero_iff _).1 hz))
  have hper : ∀ t w, h (t + 2 * π, w) = h (t, w) := fun t w => congrArg g (T.periodic 0 t w)
  obtain ⟨c, hc, hcturn⟩ := exists_forall_turn_pos (hs.of_le (by simp)) h0 hper hturn
  have hmemF : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ 1 → (T 0 q ∈ F ↔ 0 ≤ q.2.re ∧ q.2.im = 0) := fun q hq => by
    have hq' : T 0 q ∈ T.closedTube := mem_iUnion.2 ⟨0, q, ⟨mem_univ _, by simpa using hq⟩, rfl⟩
    rw [← and_iff_left hq' (a := T 0 q ∈ F), ← mem_inter_iff, hF]
    constructor
    · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, hts⟩
      have := (T.injective (s := t) (t := q.1) hts).2.1
      rw [← this]
      exact ⟨by simpa using hs.1, by simp⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(q.1, q.2.re), ⟨mem_univ _, h1, (Complex.re_le_norm _).trans hq⟩, ?_⟩
      exact congrArg (T 0) (Prod.ext rfl (Complex.ext rfl (by simpa using h2.symm)))
  have hsign : ∀ q : ℝ × ℂ, q.2 ≠ 0 → ‖q.2‖ ≤ 1 →
      ((0 < (h q).re ∧ (h q).im = 0) ↔ 0 < q.2.re ∧ q.2.im = 0) := fun q hq hq1 => by
    have hpos : ∀ z : ℂ, z ≠ 0 → ((0 < z.re ∧ z.im = 0) ↔ 0 ≤ z.re ∧ z.im = 0) := fun z hz =>
      ⟨fun h' => ⟨h'.1.le, h'.2⟩, fun h' => ⟨lt_of_le_of_ne h'.1 fun h0 =>
        hz (Complex.ext h0.symm h'.2), h'.2⟩⟩
    rw [hpos _ (hne q hq), hpos _ hq, ← hmemF q hq1, hg.mem_iff]
    refine ⟨fun h' => ⟨(h q).re, h'.1, Complex.ext rfl h'.2⟩, ?_⟩
    rintro ⟨r, hr, h'⟩
    have h'' : h q = r := h'
    simp [h'', hr]
  -- the difference of the two angles
  set r := min c 1 with hr
  have hr0 : 0 < r := lt_min hc one_pos
  have hrc : r ≤ c := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ × ℂ → ℝ, δ = fun q => cutArg q.2 - cutArg (h q) := ⟨_, rfl⟩
  have hδs : ∀ q : ℝ × ℂ, q.2 ≠ 0 → ‖q.2‖ < r → ContDiffAt ℝ ∞ δ q := fun q hq hqr => by
    rw [hδ]
    refine contDiffAt_cutArg_sub hs.contDiffAt hq (hne q hq) ?_ fun h1 h2 => ?_
    · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hq,
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hqr] with q' h1 h2
      exact hsign q' h1 (le_trans (le_of_lt h2) hr1)
    · obtain ⟨h3, h4⟩ := (hsign q hq (hqr.le.trans hr1)).2 ⟨h1, h2⟩
      have h5 := hcturn q.1 q.2 hq (hqr.trans_le hrc)
      have h6 : ((0 : ℝ), Complex.I * q.2) = q.2.re • ((0 : ℝ), Complex.I) := by
        refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp [h2]
      rw [h6, map_smul, show h (q.1, q.2) = ((h q).re : ℂ) from
        Complex.ext rfl (by simpa using h4), Complex.conj_ofReal, Complex.im_ofReal_mul,
        Complex.smul_im, smul_eq_mul] at h5
      exact (mul_pos_iff_of_pos_left h1).1 ((mul_pos_iff_of_pos_left h3).1 h5)
  -- cut off away from the core
  set χ : ℂ → ℝ := fun w => Real.smoothTransition ((4 * r ^ 2 / 9 - ‖w‖ ^ 2) / (r ^ 2 / 3)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ1 : ∀ w, ‖w‖ < r / 3 → χ w = 1 := fun w hw => Real.smoothTransition.one_of_one_le <| by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  have hχ0 : ∀ w, 2 * r / 3 ≤ ‖w‖ → χ w = 0 := fun w hw => Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) (by positivity)
  have hχrot : ∀ (s : ℝ) (w : ℂ), χ (Complex.exp (s * Complex.I) * w) = χ w := fun s w => by
    simp only [hχ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set β₀ : ℝ × ℂ → ℝ := fun q => χ q.2 * δ q with hβ₀
  have hβ₀s : ∀ q : ℝ × ℂ, q.2 ≠ 0 → ContDiffAt ℝ ∞ β₀ q := fun q hq => by
    rcases lt_or_ge ‖q.2‖ r with hqr | hqr
    · exact (hχs.contDiffAt.comp q contDiffAt_snd).mul (hδs q hq hqr)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show 2 * r / 3 < ‖q.2‖ by linarith)] with q' hq'
      simp only [hβ₀, hχ0 _ (le_of_lt hq'), zero_mul]
  set β : M → ℝ := Function.extend (T 0) β₀ 0 with hβ
  have hβT : ∀ q, β (T 0 q) = β₀ q := fun q => by
    refine Function.FactorsThrough.extend_apply (fun a b hab => ?_) _ q
    have h1 : a.2 = b.2 := (T.injective (s := a.1) (t := b.1) hab).2.1
    have h2 : h a = h b := congrArg g hab
    simp only [hβ₀, hδ, h1, h2]
  have hβ0 : ∀ x ∉ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (2 * r / 3)), β x = 0 := fun x hx => by
    by_cases hxT : ∃ q, T 0 q = x
    · obtain ⟨q, rfl⟩ := hxT
      have : 2 * r / 3 < ‖q.2‖ := not_le.1 fun h' =>
        hx ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 h'⟩, rfl⟩
      rw [hβT, hβ₀]
      simp only [hχ0 _ this.le, zero_mul]
    · exact Function.extend_apply' _ _ _ hxT
  have hcl : IsClosed (T 0 '' (univ ×ˢ closedBall (0 : ℂ) (2 * r / 3))) :=
    (T.isCompact_image_closedBall 0 _).isClosed
  have hβs : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ β x := fun x hx => by
    by_cases hxT : x ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (2 * r / 3))
    · obtain ⟨q, -, rfl⟩ := hxT
      exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self 0 q)
        (T.mfderiv_self_bijective 0 q) (hβ₀s q fun h' => hx ((hcar q).2 h')).contMDiffAt
        (Eventually.of_forall hβT)
    · exact contMDiffAt_const.congr_of_eventuallyEq
        ((hcl.isOpen_compl.eventually_mem hxT).mono fun y hy => hβ0 y hy)
  set P : M → ℂ := fun x => ‖g x‖⁻¹ • g x * Complex.exp ((β x : ℝ) * Complex.I) with hP
  have hgx : ∀ x ∉ K.carrier, g x ≠ 0 := fun x hx h => hx ((hg.eq_zero_iff x).1 h)
  have hPs : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P x := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖⁻¹ • p.1 * Complex.exp ((p.2 : ℝ) * Complex.I))
        (g x, β x) :=
      ((contDiffAt_direction (hgx x hx)).comp (g x, β x) contDiffAt_fst).mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp.contDiffAt)
    exact h1.contMDiffAt.comp x ((hg.contMDiff x).prodMk_space (hβs x hx))
  have hP1 : ∀ x ∉ K.carrier, ‖P x‖ = 1 := fun x hx => by
    rw [hP, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hgx x hx))]
  have hPT : ∀ q : ℝ × ℂ, q.2 ≠ 0 → P (T 0 q) = Complex.exp
      (((1 - χ q.2) * cutArg (h q) + χ q.2 * cutArg q.2 : ℝ) * Complex.I) := fun q hq => by
    have h1 : ‖g (T 0 q)‖⁻¹ • g (T 0 q) = Complex.exp ((cutArg (h q) : ℝ) * Complex.I) := by
      rw [exp_cutArg (hne q hq), Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
      rfl
    simp only [hP]
    rw [h1, hβT, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [hβ₀, hδ]
    ring
  refine ⟨P, r / 3, by positivity, fun x hx => ⟨hPs x hx, hP1 x hx, ?_⟩, fun t w hw hwr => ?_,
    fun x hx => ?_⟩
  · by_cases hxT : x ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (2 * r / 3))
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hxT
      have hqr : ‖q.2‖ < r := (mem_closedBall_zero_iff.1 hq).trans_lt (by linarith)
      have hq0 : q.2 ≠ 0 := fun h' => hx ((hcar q).2 h')
      intro hd
      set γ : ℝ → ℝ × ℂ := fun s => (q.1, Complex.exp (s * Complex.I) * q.2) with hγ
      have hγ0 : γ 0 = q := by simp [hγ]
      have hγn : ∀ s, ‖(γ s).2‖ = ‖q.2‖ := fun s => by
        simp only [hγ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hγne : ∀ s, (γ s).2 ≠ 0 := fun s => norm_ne_zero_iff.1 (by rw [hγn]; simpa using hq0)
      have hγd : HasDerivAt γ (0, Complex.I * q.2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * q.2)
            (Complex.I * q.2) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
            Complex.I).cexp.mul_const q.2
        exact (hasDerivAt_const (0 : ℝ) q.1).prodMk h1
      have hcomp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℂ → E},
          DifferentiableAt ℝ f q → HasDerivAt (f ∘ γ) (fderiv ℝ f q (0, Complex.I * q.2)) 0 :=
        fun {E} _ _ {f} hf => by
          have h1 : HasFDerivAt f (fderiv ℝ f q) (γ 0) := hγ0.symm ▸ hf.hasFDerivAt
          exact h1.comp_hasDerivAt 0 hγd
      have hψ := hcomp ((hδs q hq0 hqr).differentiableAt (by simp))
      set d := fderiv ℝ δ q (0, Complex.I * q.2) with hd'
      have hw0 : (‖q.2‖ : ℂ) ≠ 0 := by simpa using hq0
      have hdir : ∀ s, Complex.exp ((cutArg (γ s).2 : ℝ) * Complex.I) =
          Complex.exp (s * Complex.I) * (q.2 / (‖q.2‖ : ℂ)) := fun s => by
        rw [exp_cutArg (hγne s), hγn]
        ring
      have hd1 : d < 1 := by
        refine deriv_lt_one (hcomp (hs.differentiable (by simp) q)) hψ ?_
          (Eventually.of_forall fun s => ⟨‖h (γ s)‖ / ‖q.2‖, ?_⟩) (w := q.2)
        · rw [Function.comp_apply, hγ0]
          exact hcturn q.1 q.2 hq0 (hqr.trans_le hrc)
        · have h1 := exp_cutArg (hne _ (hγne s))
          rw [eq_div_iff (by simpa using hne _ (hγne s)),
            show cutArg (h (γ s)) = cutArg (γ s).2 - δ (γ s) by simp [hδ], Complex.ofReal_sub,
            sub_mul, Complex.exp_sub, hdir] at h1
          refine h1.symm.trans ?_
          rw [Function.comp_apply, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          push_cast
          ring
      -- the angle turns with the disc
      have hk0 : 0 ≤ χ q.2 := Real.smoothTransition.nonneg _
      have hk1 : χ q.2 ≤ 1 := Real.smoothTransition.le_one _
      have hPγ : (P ∘ T 0) ∘ γ = fun s => q.2 / (‖q.2‖ : ℂ) *
          Complex.exp ((s - (1 - χ q.2) * (δ ∘ γ) s : ℝ) * Complex.I) := funext fun s => by
        show P (T 0 (γ s)) = _
        rw [hPT _ (hγne s), show χ (γ s).2 = χ q.2 from hχrot s q.2,
          show (1 - χ q.2) * cutArg (h (γ s)) + χ q.2 * cutArg (γ s).2 =
            cutArg (γ s).2 + -((1 - χ q.2) * (δ ∘ γ) s) by
              simp only [hδ, Function.comp_apply]
              ring,
          Complex.ofReal_add, add_mul, Complex.exp_add, hdir, sub_eq_add_neg s,
          Complex.ofReal_add s, add_mul, Complex.exp_add]
        ring
      have h1 := hcomp (f := P ∘ T 0) (((hPs _ hx).mdifferentiableAt (by simp)).comp q
        ((T.contMDiff_self 0 q).mdifferentiableAt (by simp))).differentiableAt
      rw [fderiv_comp_tube T ((hPs _ hx).mdifferentiableAt (by simp)), hPγ] at h1
      have h2 := (((((hasDerivAt_id (0 : ℝ)).sub (hψ.const_mul (1 - χ q.2))).ofReal_comp).mul_const
        Complex.I).cexp.const_mul (q.2 / (‖q.2‖ : ℂ)))
      have h3 := h1.unique h2
      rw [show mvfderiv (𝓡 3) P (T 0 q) = 0 from hd] at h3
      refine absurd h3.symm (mul_ne_zero (div_ne_zero hq0 hw0) (mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero)))
      have h4 : (1 - χ q.2) * d < 1 := by
        rcases le_or_gt d 0 with h5 | h5 <;> nlinarith
      linarith
    · intro hd
      obtain ⟨v, hv⟩ := hg.regular x hx
      have he : P =ᶠ[𝓝 x] (fun z : ℂ => ‖z‖⁻¹ • z) ∘ g :=
        (hcl.isOpen_compl.eventually_mem hxT).mono fun y hy => by simp [hP, hβ0 y hy]
      have h1 := mfderiv_comp_apply x
        ((contDiffAt_direction (hgx x hx)).differentiableAt (by simp)).mdifferentiableAt
        ((hg.contMDiff x).mdifferentiableAt (by simp)) v
      rw [← he.mfderiv_eq, hd, mfderiv_eq_fderiv] at h1
      have h2 := FarFloer.FibredDetection.im_conj_mul_fderiv_direction (hgx x hx)
        (mvfderiv (𝓡 3) g x v)
      rw [show fderiv ℝ (fun z : ℂ => ‖z‖⁻¹ • z) (g x) (mvfderiv (𝓡 3) g x v) = 0 from h1.symm,
        mul_zero, Complex.zero_im] at h2
      exact hv ((mul_eq_zero.1 h2.symm).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 (hgx x hx))))
  · rw [hPT (t, w) hw]
    simp only [hχ1 w hwr]
    rw [← exp_cutArg hw]
    congr 3
    ring
  · have hpi := Real.pi_pos
    by_cases hxT : x ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (2 * r / 3))
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hxT
      have hq1 : ‖q.2‖ ≤ 1 := (mem_closedBall_zero_iff.1 hq).trans (by linarith)
      have hq0 : q.2 ≠ 0 := fun h' => hx ((hcar q).2 h')
      have hb : T 0 q ∈ F ↔ cutArg q.2 = 2 * π := by
        rw [hmemF q hq1, cutArg_eq_two_pi_iff]
        exact ⟨fun h' => ⟨lt_of_le_of_ne h'.1 fun h0 => hq0 (Complex.ext h0.symm h'.2), h'.2⟩,
          fun h' => ⟨h'.1.le, h'.2⟩⟩
      have ha : cutArg (h q) = 2 * π ↔ cutArg q.2 = 2 * π := by
        rw [cutArg_eq_two_pi_iff, cutArg_eq_two_pi_iff, hsign q hq0 hq1]
      have hk0 : 0 ≤ χ q.2 := Real.smoothTransition.nonneg _
      have hk1 : χ q.2 ≤ 1 := Real.smoothTransition.le_one _
      have ha0 := cutArg_pos (h q)
      have ha1 := cutArg_le (h q)
      have hb0 := cutArg_pos q.2
      have hb1 := cutArg_le q.2
      rw [hPT q hq0, hb, Complex.exp_eq_one_iff]
      set k := χ q.2
      set a := cutArg (h q)
      set b := cutArg q.2
      constructor
      · rintro ⟨n, hn⟩
        have hn' : (1 - k) * a + k * b = n * (2 * π) := by
          have := congrArg Complex.im hn
          simpa using this
        have hn0 : 0 < n := by
          have h1 : 0 < (1 - k) * a + k * b := by
            rcases hk0.eq_or_lt with h' | h'
            · rw [← h']; linarith
            · nlinarith [mul_pos h' hb0, mul_nonneg (sub_nonneg.2 hk1) ha0.le]
          rw [hn'] at h1
          exact_mod_cast pos_of_mul_pos_left h1 (by positivity)
        have h2 : 2 * π ≤ (1 - k) * a + k * b := by
          rw [hn']
          exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn0)
        rcases hk0.eq_or_lt with h' | h'
        · exact ha.1 (le_antisymm ha1 (by rw [← h'] at h2; linarith))
        · refine le_antisymm hb1 ?_
          by_contra! h3
          nlinarith [mul_lt_mul_of_pos_left h3 h', mul_le_mul_of_nonneg_left ha1 (sub_nonneg.2 hk1)]
      · intro hb2
        refine ⟨1, ?_⟩
        rw [ha.2 hb2, hb2]
        push_cast
        ring
    · have hPx : P x = ‖g x‖⁻¹ • g x := by simp [hP, hβ0 x hxT]
      have hn : ‖g x‖ ≠ 0 := norm_ne_zero_iff.2 (hgx x hx)
      rw [hPx, hg.mem_iff]
      constructor
      · intro h'
        refine ⟨‖g x‖, norm_nonneg _, ?_⟩
        rw [← smul_inv_smul₀ hn (g x), h', norm_smul, norm_norm, norm_one, mul_one]
        simp
      · rintro ⟨s, hs, h'⟩
        have hs0 : s ≠ 0 := fun h0 => hgx x hx (by rw [h', h0, Complex.ofReal_zero])
        rw [h', Complex.norm_real, Real.norm_of_nonneg hs, Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hs0, Complex.ofReal_one]

end FurtherTheorems.ZeroSurgery
