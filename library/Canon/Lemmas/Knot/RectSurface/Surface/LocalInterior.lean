/-
The level curves near the inner points of the lines of a spine.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Level
import Canon.Lemmas.Knot.RectSurface.Surface.Local

/-!
# Level curves near an inner point of an interval

Near a point of a circle that is no vertex and no joint the level curves keep off the plane and
off the line, and move along it (`Knot.SpineModel.eventually_interior`), so they are switched
without switches (`Knot.SpineModel.exists_isLocallySwitched_interior`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ} {k : ℕ}

/-- A point of a circle over one of its ends is that end. -/
theorem loopX_ne_root (hr : IsRoots g a) (hk : k < 2 * g) {θ : ℝ}
    (hfst : k = 0 ∨ ∀ n : ℤ, θ ≠ n * (2 * π))
    (hsnd : k + 1 = 2 * g ∨ ∀ n : ℤ, θ ≠ π + n * (2 * π)) :
    (k = 0 ∨ loopX a k θ ≠ a k) ∧ (k + 1 = 2 * g ∨ loopX a k θ ≠ a (k + 1)) := by
  have hrad := (rad_pos hr hk).ne'
  refine ⟨hfst.imp_right fun hne he => ?_, hsnd.imp_right fun hne he => ?_⟩
  · rw [loopX_ofReal, Complex.ofReal_inj] at he
    have h1 : rad a k * Real.cos θ = rad a k := by
      simp only [mid, rad] at he ⊢
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 ((mul_eq_left₀ hrad).1 h1)
    exact hne n hn.symm
  · rw [loopX_ofReal, Complex.ofReal_inj] at he
    have h1 : rad a k * Real.cos θ = -rad a k := by
      simp only [mid, rad] at he ⊢
      linarith
    have h2 : Real.cos θ = -1 := mul_left_cancel₀ hrad (by rw [h1, mul_neg, mul_one])
    obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.1 h2
    exact hne n hn.symm

/-- **Near an inner point of an interval.**  The coordinate `l` is constant on the curve near `θ`
and the normal field crosses it; the coordinate `m` moves there.  Then nearby the level curves
avoid that value of `l` and move along `m`. -/
theorem eventually_interior (hr : IsRoots g a) (hk : k < 2 * g) {θ : ℝ}
    (hfst : k = 0 ∨ ∀ n : ℤ, θ ≠ n * (2 * π))
    (hsnd : k + 1 = 2 * g ∨ ∀ n : ℤ, θ ≠ π + n * (2 * π))
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hθO : loop g a k θ ∈ O) (hfs : ContDiffOn ℝ ∞ f O)
    (hjet : ∀ φ : ℝ, f (loop g a k φ) = d.c k φ ∧
      fderiv ℝ (f ∘ loop g a k) φ = tangentMap (deriv (d.c k) φ) (d.ν k φ))
    {l m : Fin 3} {X : ℝ} {J : Set ℝ} (hJ : J ∈ 𝓝 θ) (hX : ∀ φ ∈ J, d.c k φ l = X)
    (hν : d.ν k θ l ≠ 0) (hm : deriv (d.c k) θ m ≠ 0) :
    ∀ᶠ q in 𝓝 (loop g a k θ), ∀ u > 0, ∀ t, level g a u t = q →
      f q l ≠ X ∧ deriv (fun t => f (level g a u t)) t m ≠ 0 := by
  set p := loop g a k (θ : ℂ) with hp
  set F : ℂ → EuclideanSpace ℝ (Fin 3) := f ∘ loop g a k with hF
  have hdom := ofReal_mem_loopDomain hr hk θ
  have hfd : ∀ᶠ ζ in 𝓝 (θ : ℂ), ζ ∈ loopDomain g a k ∧ loop g a k ζ ∈ O :=
    Filter.Eventually.and ((isOpen_loopDomain g a k).mem_nhds hdom)
      ((contDiffAt_loop hdom).continuousAt.preimage_mem_nhds (hO.mem_nhds hθO))
  have hFd : ∀ᶠ ζ in 𝓝 (θ : ℂ), ContDiffAt ℝ ∞ F ζ := hfd.mono fun ζ hζ =>
    ContDiffAt.comp ζ (hfs.contDiffAt (hO.mem_nhds hζ.2))
      (((contDiffAt_loop hζ.1).restrict_scalars ℝ).of_le (by simp))
  have hdF : ContinuousAt (fderiv ℝ F) (θ : ℂ) :=
    (hFd.self_of_nhds.fderiv_right (m := 0) (by norm_cast)).continuousAt
  have happ : ∀ (v : ℂ) (j : Fin 3), ContinuousAt (fun ζ => fderiv ℝ F ζ v j) (θ : ℂ) := fun v j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt).comp
      (hdF.clm_apply continuousAt_const)
  have hFθ : fderiv ℝ F θ = tangentMap (deriv (d.c k) θ) (d.ν k θ) := (hjet θ).2
  -- a ball about the parameter
  obtain ⟨e, he, hball⟩ : ∃ e > 0, ∀ ζ ∈ Metric.ball (θ : ℂ) e, ζ ∈ loopDomain g a k ∧
      loop g a k ζ ∈ O ∧ ContDiffAt ℝ ∞ F ζ ∧ fderiv ℝ F ζ I l ≠ 0 ∧ ζ.re ∈ J := by
    have h1 : ∀ᶠ ζ in 𝓝 (θ : ℂ), fderiv ℝ F ζ I l ≠ 0 :=
      (happ I l).eventually_ne (by rw [hFθ]; simpa [tangentMap_apply] using hν)
    have h2 : ∀ᶠ ζ in 𝓝 (θ : ℂ), ζ.re ∈ J :=
      continuous_re.continuousAt.preimage_mem_nhds (by simpa using hJ)
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hfd.and (hFd.and (h1.and h2)))
    exact ⟨e, he, fun ζ hζ => ⟨(hb ζ hζ).1.1, (hb ζ hζ).1.2, (hb ζ hζ).2⟩⟩
  -- the parameter of a point
  set Z : ℂ × ℂ → ℂ := fun q => θ + -I * log (eta g a k q * exp (-(θ * I))) with hZ
  have hxp : p.1 ∈ domain g a k := hdom
  have heta : eta g a k p = exp (θ * I) := eta_loop hr hk _
  have h1 : eta g a k p * exp (-(θ * I)) = 1 := by rw [heta, ← exp_add, add_neg_cancel, exp_zero]
  have hZp : Z p = θ := by rw [hZ]; simp [h1]
  have hZc : ContinuousAt Z p := by
    have hc : ContinuousAt (fun q => eta g a k q * exp (-(θ * I))) p :=
      ((contDiffAt_eta hr hk hxp).continuousAt).mul continuousAt_const
    have hlog : ContinuousAt log (eta g a k p * exp (-(θ * I))) := by
      rw [h1]
      exact continuousAt_clog one_mem_slitPlane
    exact continuousAt_const.add (continuousAt_const.mul
      (ContinuousAt.comp (g := log) hlog hc))
  have hnev := loopX_ne_root hr hk hfst hsnd
  obtain ⟨R₀, hR₀, hR₀e⟩ := exists_pos_edgeRatio hr hk (x := mid a k - rad a k * Real.cos θ)
    (by have := re_loopX_mem hr hk θ; rwa [loopX_ofReal, ofReal_re] at this)
    (hnev.1.imp_right fun hne hx => hne (by rw [loopX_ofReal, hx]))
    (hnev.2.imp_right fun hne hx => hne (by rw [loopX_ofReal, hx]))
  rw [← loopX_ofReal] at hR₀e
  have hRc : ContinuousAt (fun q : ℂ × ℂ => edgeRatio g a k q.1) p :=
    ContinuousAt.comp (g := edgeRatio g a k) (continuousAt_edgeRatio hnev.1 hnev.2)
      continuousAt_fst
  have hsector : ∀ᶠ q in 𝓝 p, 0 < (edgeRatio g a k q.1).re ∧
      |(edgeRatio g a k q.1).im| * |fderiv ℝ F (Z q) I m| <
        2 * (edgeRatio g a k q.1).re * |fderiv ℝ F (Z q) 1 m| := by
    have hr0 : edgeRatio g a k p.1 = (R₀ : ℂ) := hR₀e
    have hre : ContinuousAt (fun q : ℂ × ℂ => (edgeRatio g a k q.1).re) p :=
      continuous_re.continuousAt.comp hRc
    have him : ContinuousAt (fun q : ℂ × ℂ => |(edgeRatio g a k q.1).im|) p :=
      (continuous_im.continuousAt.comp hRc).abs
    have hcomp : ∀ v, ContinuousAt (fun q => fderiv ℝ F (Z q) v m) p := fun v =>
      ContinuousAt.comp (g := fun ζ => fderiv ℝ F ζ v m) (f := Z) (hZp.symm ▸ happ v m) hZc
    refine (hre.eventually (eventually_gt_nhds (by simpa [hr0] using hR₀))).and
      ((him.mul (hcomp I).abs).eventually_lt ((continuousAt_const.mul hre).mul (hcomp 1).abs) ?_)
    simp only [Pi.mul_apply, hr0, hZp, hFθ]
    simp [tangentMap_apply, hR₀, hm]
  have hZball : ∀ᶠ q in 𝓝 p, Z q ∈ Metric.ball (θ : ℂ) e :=
    hZc.preimage_mem_nhds (by rw [hZp]; exact Metric.ball_mem_nhds _ he)
  filter_upwards [hsector, hZball,
    continuousAt_fst.preimage_mem_nhds ((isOpen_domain g a k).mem_nhds hxp),
    continuousAt_fst.eventually_ne (y := (a k : ℂ)) (x := p) |> fun hne =>
      (Filter.eventually_all.2 fun hk0 : k ≠ 0 => hne (hnev.1.resolve_left hk0)),
    continuousAt_fst.eventually_ne (y := (a (k + 1) : ℂ)) (x := p) |> fun hne =>
      (Filter.eventually_all.2 fun hk1 : k + 1 ≠ 2 * g => hne (hnev.2.resolve_left hk1))]
    with q ⟨hq1, hq2⟩ hqb hqd hqa hqb' u hu t ht
  subst ht
  obtain ⟨hζd, hζO, hFζ, -, hζJ⟩ := hball _ hqb
  set ζ := Z (level g a u t)
  -- the parameter gives the point
  obtain ⟨hne, hloop⟩ := eta_ne_zero_and_loop_eq hr hk (level_mem_curve hr hu t) hqd
  have hq : loop g a k ζ = level g a u t := by
    have hexp : exp (ζ * I) = exp (-I * log (eta g a k (level g a u t)) * I) := by
      have e1 : ∀ L : ℂ, -I * L * I = L := fun L => by linear_combination (-L) * I_mul_I
      simp only [ζ, hZ, add_mul, e1, exp_add, exp_log hne,
        exp_log (mul_ne_zero hne (exp_ne_zero _))]
      rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
    have e : ζ = -I * log (eta g a k (level g a u t)) + n * (2 * π) :=
      mul_right_cancel₀ I_ne_zero (by rw [hn]; ring)
    rw [e, ← hloop, hloop]
    exact ((show Function.Periodic (loop g a k) (2 * π) from loop_add_two_pi g a k).int_mul n
      _).trans hloop
  obtain ⟨c, hc, hcc⟩ := exists_deriv_level_eq hr hk hu (θ := t) hζd hq.symm
  have hcc' := hcc ⟨or_iff_not_imp_left.2 hqa, or_iff_not_imp_left.2 hqb'⟩
  refine ⟨fun hl => ?_, ?_⟩
  · -- off the line, by Rolle's theorem
    have him : ζ.im ≠ 0 := fun h0 => level_not_mem_spine hu t (by
      rw [← hq, show ζ = ((ζ.re : ℝ) : ℂ) from Complex.ext rfl (by simp [h0])]
      exact loop_mem_spine hr hk ζ.re)
    have hseg : ∀ s ∈ uIcc 0 ζ.im, (ζ.re : ℂ) + s * I ∈ Metric.ball (θ : ℂ) e := fun s hs => by
      have h2 : dist ((ζ.re : ℂ) + s * I) θ ≤ dist ζ θ := by
        simp only [dist_eq, norm_def, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
          ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
        rcases le_total 0 ζ.im with h3 | h3
        · rw [uIcc_of_le h3] at hs
          exact mul_self_le_mul_self hs.1 hs.2
        · rw [uIcc_of_ge h3] at hs
          nlinarith [hs.1, hs.2]
      exact h2.trans_lt hqb
    set G : ℝ → ℝ := fun s => F ((ζ.re : ℂ) + s * I) l with hG
    have hder : ∀ s ∈ uIcc 0 ζ.im,
        HasDerivAt G (fderiv ℝ F ((ζ.re : ℂ) + s * I) I l) s := fun s hs => by
      have hl' : HasDerivAt (fun s : ℝ => (ζ.re : ℂ) + s * I) I s := by
        simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (ζ.re : ℂ)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt s
        ((((hball _ (hseg s hs)).2.2.1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s
          hl')
    have h0 : G 0 = X := by
      simp only [hG, ofReal_zero, zero_mul, add_zero, hF, comp_apply, (hjet ζ.re).1]
      exact hX _ hζJ
    have h1 : G ζ.im = X := by
      simp only [hG, re_add_im, hF, comp_apply, hq]
      exact hl
    rcases lt_or_gt_of_ne him with hv | hv
    · obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hv
        (fun s hs => ((hder s (by rwa [uIcc_of_ge hv.le])).continuousAt).continuousWithinAt)
        (h1.trans h0.symm)
        fun s hs => hder s (by rw [uIcc_of_ge hv.le]; exact Ioo_subset_Icc_self hs)
      exact (hball _ (hseg s (by rw [uIcc_of_ge hv.le]; exact Ioo_subset_Icc_self hs))).2.2.2.1 hs0
    · obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hv
        (fun s hs => ((hder s (by rwa [uIcc_of_le hv.le])).continuousAt).continuousWithinAt)
        (h0.trans h1.symm)
        fun s hs => hder s (by rw [uIcc_of_le hv.le]; exact Ioo_subset_Icc_self hs)
      exact (hball _ (hseg s (by rw [uIcc_of_le hv.le]; exact Ioo_subset_Icc_self hs))).2.2.2.1 hs0
  · -- along the line
    have hld := (((contDiffAt_loop hζd).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      ).restrictScalars ℝ
    have hfd' : DifferentiableAt ℝ f (level g a u t) :=
      (hfs.contDiffAt (hO.mem_nhds (hq ▸ hζO))).differentiableAt (by simp)
    have hP : deriv (fun t => f (level g a u t)) t = fderiv ℝ F ζ c := by
      have h2 := (hfd'.hasFDerivAt.comp_hasDerivAt t
        (((contDiff_level (g := g) (a := a) hu).differentiable (by simp)) t).hasDerivAt).deriv
      rw [Function.comp_def] at h2
      have hfq : DifferentiableAt ℝ f (loop g a k ζ) := by rw [hq]; exact hfd'
      have h3 : HasFDerivAt F _ ζ := hfq.hasFDerivAt.comp ζ hld
      rw [h2, hc, h3.fderiv, hq]
      simp
    rw [hP, ← re_add_im c, map_add, show ((c.re : ℝ) : ℂ) = c.re • (1 : ℂ) by simp,
      show ((c.im : ℝ) : ℂ) * I = c.im • I by simp, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    set R := edgeRatio g a k (level g a u t).1
    have e4 : (c * c).re = 4 * R.re ∧ (c * c).im = 4 * R.im := by
      rw [hcc']; simp [mul_re, mul_im]
    obtain ⟨-, hle⟩ := abs_im_le_of_mem_sector (ε := |R.im| / (2 * R.re))
      (by rw [e4.1]; linarith) (by
        rw [e4.1, e4.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        refine le_of_eq ?_
        field_simp)
    intro h0
    have h5 : |c.re| * |fderiv ℝ F ζ 1 m| = |c.im| * |fderiv ℝ F ζ I m| := by
      rw [← abs_mul, ← abs_mul, eq_neg_of_add_eq_zero_left h0, abs_neg]
    have hre0 : c.re ≠ 0 := fun h1 => by
      have := e4.1
      rw [mul_re, h1] at this
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right hle (abs_nonneg (fderiv ℝ F ζ I m))
    rw [← h5, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h6
    nlinarith [mul_lt_mul_of_pos_left hq2 (abs_pos.2 hre0)]

/-- **The level curves near an inner point of an interval.** -/
theorem exists_isLocallySwitched_interior (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (hf : IsSignFramed g d r)
    (hη : IsGap g r η) (hk : k < 2 * g) {θ : ℝ}
    (hfst : k = 0 ∨ ∀ n : ℤ, θ ≠ n * (2 * π))
    (hsnd : k + 1 = 2 * g ∨ ∀ n : ℤ, θ ≠ π + n * (2 * π)) (hτ : ∀ i, θ ≠ (r k).τ i)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hθO : loop g a k θ ∈ O) (hfs : ContDiffOn ℝ ∞ f O)
    (hjet : ∀ φ : ℝ, f (loop g a k φ) = d.c k φ ∧
      fderiv ℝ (f ∘ loop g a k) φ = tangentMap (deriv (d.c k) φ) (d.ν k φ)) :
    ∃ U ∈ 𝓝 (loop g a k θ), IsLocallySwitched g a d r η f U
      (fun j : Empty => j.elim) (fun j : Empty => j.elim) := by
  classical
  have hR := h.rail k hk
  have hc : Differentiable ℝ (d.c k) := (h.data.smooth_c k).differentiable (by simp)
  have hft : Tendsto f (𝓝 (loop g a k θ)) (𝓝 (d.c k θ)) :=
    (hjet θ).1 ▸ (hfs.continuousOn.continuousAt (hO.mem_nhds hθO)).tendsto
  have hco : ∀ l : Fin 3, Tendsto (fun q => f q l) (𝓝 (loop g a k θ)) (𝓝 (d.c k θ l)) := fun l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto _).comp hft
  obtain ⟨q₀, hq | hq⟩ := hR.exists_mem θ
  · have hq' : θ ∈ Ioo ((r k).τ (2 * q₀)) ((r k).τ (2 * q₀ + 1)) :=
      ⟨lt_of_le_of_ne hq.1 (hτ _).symm, lt_of_le_of_ne hq.2 (hτ _)⟩
    have hz : 0 < d.c k θ 2 := by
      refine (hl.vertical k hk q₀ θ hq').resolve_right fun hh => ?_
      obtain ⟨-, j, rfl, hlp⟩ := hh
      have e1 : loop g a (j + 1) ((0 : ℝ) : ℂ) = loop g a j ((π : ℝ) : ℂ) := by
        refine Prod.ext ?_ (by simp [loop])
        show loopX a (j + 1) _ = loopX a j _
        rw [loopX_ofReal, loopX_ofReal, Real.cos_zero, Real.cos_pi, mid, rad, mid, rad]
        congr 1; ring
      obtain ⟨n, hn⟩ := loop_eq_loop_self hr hk (hlp.trans e1.symm)
      exact (hfst.resolve_left (Nat.succ_ne_zero j)) n (by simpa using hn)
    have hX := hR.vertical q₀ θ hq
    have hp : HasVertexV r k q₀ → d.c k θ 1 ≠ d.p (k - 1) 1 := fun hv he' => by
      obtain ⟨h0, n, hn⟩ := hv
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨-, -, -, -, -, -, hc0, -⟩ := h.exists_vertex_lines hδ hk
      have hcn : d.c (j + 1) (n * (2 * π)) = d.p j := by
        have := (h.data.periodic_c (j + 1)).int_mul n 0
        rwa [zero_add, hc0] at this
      rw [Nat.add_sub_cancel] at he'
      exact (hfst.resolve_left (Nat.succ_ne_zero j)) n
        ((hR.strictMonoOn_vertI hc q₀).injOn hq (Ioo_subset_Icc_self hn) (by simp only [hcn, he']))
    have hev : ∀ᶠ q in 𝓝 (loop g a k θ), 0 < f q 2 ∧ |f q 0 - (r k).X q₀| < η ∧
        (HasVertexV r k q₀ → f q 1 ≠ d.p (k - 1) 1) ∧
        ∀ u > 0, ∀ t, level g a u t = q →
          f q 0 ≠ (r k).X q₀ ∧ deriv (fun t => f (level g a u t)) t 1 ≠ 0 := by
      refine ((hco 2).eventually (eventually_gt_nhds hz)).and (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ ?_))
      · exact (((hco 0).sub_const _).abs).eventually (eventually_lt_nhds (by
          rw [hX, sub_self, abs_zero]; exact hη.pos))
      · exact eventually_all.2 fun hv => (hco 1).eventually_ne (hp hv)
      · exact eventually_interior hr hk hfst hsnd hO hθO hfs hjet (Ioo_mem_nhds hq'.1 hq'.2)
          (fun φ hφ => hR.vertical q₀ φ (Ioo_subset_Icc_self hφ)) (hf.vertical k hk q₀ θ hq)
          (right_ne_zero_of_mul (hR.deriv_vertical q₀ θ hq').ne')
    refine ⟨_, hev, ⟨?_, ?_, ?_, ?_, ?_, fun _ _ _ _ j => j.elim, fun j => j.elim⟩⟩
    · intro u hu t ht _
      obtain ⟨-, h1, h2, h3⟩ := ht
      exact ⟨_, k, hk, q₀, h1, (h3 u hu t rfl).1, h2, rfl⟩
    · intro u _ t ht h0
      exact absurd h0 (not_le.2 ht.1)
    · intro u hu t ht _
      exact (ht.2.2.2 u hu t rfl).2
    · intro u _ t ht h0
      exact absurd h0 (not_lt.2 ht.1.le)
    · intro u _ t ht h0
      exact absurd h0 ht.1.ne'
  · have hq' : θ ∈ Ioo ((r k).τ (2 * q₀ + 1)) ((r k).τ (2 * q₀ + 2)) :=
      ⟨lt_of_le_of_ne hq.1 (hτ _).symm, lt_of_le_of_ne hq.2 (hτ _)⟩
    have hz : d.c k θ 2 < 0 := by
      refine (hl.horizontal k hk q₀ θ hq').resolve_right fun hh => ?_
      obtain ⟨-, hk1, hlp⟩ := hh
      obtain ⟨n, hn⟩ := loop_eq_loop_self hr hk hlp
      exact (hsnd.resolve_left hk1.ne) n hn
    have hY := hR.horizontal q₀ θ hq
    have hp : HasVertexH g r k q₀ → d.c k θ 0 ≠ d.p k 0 := fun hv he' => by
      obtain ⟨hk1, n, hn⟩ := hv
      obtain ⟨-, -, -, -, -, -, -, hc1, -⟩ := h.exists_vertex_lines hδ hk1
      have hcn : d.c k (π + n * (2 * π)) = d.p k := by
        rw [(h.data.periodic_c k).int_mul n π, hc1]
      exact (hsnd.resolve_left hk1.ne) n
        ((hR.strictMonoOn_horI hc q₀).injOn hq (Ioo_subset_Icc_self hn) (by simp only [hcn, he']))
    have hev : ∀ᶠ q in 𝓝 (loop g a k θ), f q 2 < 0 ∧ |f q 1 - (r k).Y q₀| < η ∧
        (HasVertexH g r k q₀ → f q 0 ≠ d.p k 0) ∧
        ∀ u > 0, ∀ t, level g a u t = q →
          f q 1 ≠ (r k).Y q₀ ∧ deriv (fun t => f (level g a u t)) t 0 ≠ 0 := by
      refine ((hco 2).eventually (eventually_lt_nhds hz)).and (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ ?_))
      · exact (((hco 1).sub_const _).abs).eventually (eventually_lt_nhds (by
          rw [hY, sub_self, abs_zero]; exact hη.pos))
      · exact eventually_all.2 fun hv => (hco 0).eventually_ne (hp hv)
      · exact eventually_interior hr hk hfst hsnd hO hθO hfs hjet (Ioo_mem_nhds hq'.1 hq'.2)
          (fun φ hφ => hR.horizontal q₀ φ (Ioo_subset_Icc_self hφ)) (hf.horizontal k hk q₀ θ hq)
          (right_ne_zero_of_mul (hR.deriv_horizontal q₀ θ hq').ne')
    refine ⟨_, hev, ⟨?_, ?_, ?_, ?_, ?_, fun _ _ _ _ j => j.elim, fun j => j.elim⟩⟩
    · intro u _ t ht h0
      exact absurd h0 (not_le.2 ht.1)
    · intro u hu t ht _
      obtain ⟨-, h1, h2, h3⟩ := ht
      exact ⟨_, k, hk, q₀, h1, (h3 u hu t rfl).1, h2, rfl⟩
    · intro u _ t ht h0
      exact absurd h0 (not_lt.2 ht.1.le)
    · intro u hu t ht _
      exact (ht.2.2.2 u hu t rfl).2
    · intro u _ t ht h0
      exact absurd h0 ht.1.ne

end Knot.SpineModel

end
