import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.CancelMinimum
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LocalDiffeomorphHessian
import Canon.Bridge.Proofs.Morse.LocalDiffeomorph

/-!
# Cancelling a minimum below a level

A minimum and a saddle of index one below a level are cancelled without changing the function on
the upper side of the level, so that the sublevel set stays.  The tube of the cancellation is
first pulled below the level by the flow.

## Main results

* `HandleCalculus.Cerf.eventually_lt_branchTube`: backwards the points of the tube axis go below
  any level above the saddle;
* `HandleCalculus.Cerf.exists_cancel_minimum_below`: the cancellation.
-/

noncomputable section

open Set Function Filter Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {p p' q x x' : M}

/-- The coordinate which makes the speed before the source linear, inverted. -/
theorem hasDerivAt_axisOrbit {K t : ℝ} (hK : 0 < K) :
    let u : ℝ → ℝ := fun t => K * Real.exp t
    let σ : ℝ → ℝ := fun t => (-u t - Real.sqrt (u t ^ 2 + 4)) / 2
    HasDerivAt σ (tubeSpeed (σ t)) t ∧ σ t < -1 := by
  intro u σ
  have hu : 0 < u t := mul_pos hK (Real.exp_pos t)
  have hud : HasDerivAt u (u t) t := (Real.hasDerivAt_exp t).const_mul K
  set w := Real.sqrt (u t ^ 2 + 4) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = u t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsq : HasDerivAt (fun t => Real.sqrt (u t ^ 2 + 4)) (u t * u t / w) t := by
    refine (((hud.fun_pow 2).add_const 4).sqrt (by positivity)).congr_deriv ?_
    simp only [← hw]
    field_simp
    ring
  have hd : HasDerivAt σ ((-u t - u t * u t / w) / 2) t := (hud.neg.sub hsq).div_const 2
  have hwu : 2 < u t + w := by nlinarith
  refine ⟨hd.congr_deriv ?_, show (-u t - w) / 2 < -1 by linarith⟩
  show (-u t - u t * u t / w) / 2 = tubeSpeed ((-u t - w) / 2)
  have h1 : ((-u t - w) / 2) ^ 2 + 1 = w * (u t + w) / 2 := by nlinarith
  have h2 : ((-u t - w) / 2) ^ 2 - 1 = u t * (u t + w) / 2 := by nlinarith
  rw [tubeSpeed, h1, h2]
  have : u t + w ≠ 0 := by positivity
  field_simp
  ring

variable (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 (n + 1)) f) (hF : IsFlowOf φ X)
include h hf hF

/-- Backwards every point of the axis of a tube about a branch falls below a level which is above
the source and the saddle. -/
theorem eventually_lt_branchTube {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) {a d c : ℝ} (ha : 0 < a) (had : a < d)
    (hd : d < 1)
    (hseg : ∀ s ∈ Icc (-3) d, EuclideanSpace.single 0 s ∈ e.target)
    (hep : e.symm (EuclideanSpace.single 0 (-1)) = p) (heq : e.symm 0 = q)
    (hfield : ∀ y ∈ e.target,
      differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (tubeField y) = X (e.symm y))
    (hp : f p < c) (hq : f q < c) {s : ℝ} (hs : s ∈ Icc (-3) d) :
    ∀ᶠ τ in atBot, f (φ τ (e.symm (EuclideanSpace.single 0 s))) < c := by
  have hsuff : ∀ {z : M}, (∃ τ, f (φ τ z) < c) → ∀ᶠ τ in atBot, f (φ τ z) < c :=
    fun {z} ⟨τ₀, hτ₀⟩ => (eventually_le_atBot τ₀).mono fun τ hτ =>
      (h.monotone_height hF hf.1 z hτ).trans_lt hτ₀
  refine hsuff ?_
  set F : ℝ → ℝ := fun r => f (e.symm (EuclideanSpace.single 0 r))
  have hcurve : ∀ {γ : ℝ → ℝ} {v t : ℝ}, γ t ∈ Icc (-3) d → HasDerivAt γ v t →
      v = tubeSpeed (γ t) →
      HasMFDerivAt 𝓘(ℝ) (𝓡 (n + 1)) (fun u => e.symm (EuclideanSpace.single 0 (γ u))) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (e.symm (EuclideanSpace.single 0 (γ t))))) := by
    intro γ v t hγ hd' hv
    have hl : HasDerivAt (fun u => (EuclideanSpace.single 0 (γ u) : EuclideanSpace ℝ (Fin (n + 1))))
        (tubeField (EuclideanSpace.single 0 (γ t))) t := by
      rw [tubeField_single, ← hv]
      simpa only [smul_single_one] using
        hd'.smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    have hm := ((mdifferentiable_chart he).mdifferentiableAt_symm (hseg _ hγ)).hasMFDerivAt.comp t
      hl.hasFDerivAt.hasMFDerivAt
    refine hm.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    refine Eq.trans ?_ (one_smul ℝ (X (e.symm (EuclideanSpace.single 0 (γ t))))).symm
    refine Eq.trans ?_ (hfield _ (hseg _ hγ))
    exact congrArg (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm _) (one_smul ℝ _)
  have hdF : ∀ r ∈ Icc (-3) d, ∃ v, HasDerivAt F v r ∧ 0 ≤ tubeSpeed r * v := fun r hr => by
    have hsm : DifferentiableAt ℝ (fun r => F r) r := by
      have h1 : ContDiffAt ℝ ∞ (f ∘ e.symm) (EuclideanSpace.single 0 r) :=
        (contMDiffOn_iff_contDiffOn.1 (hf.1.comp_contMDiffOn
          (contMDiffOn_symm_of_mem_maximalAtlas he))).contDiffAt
            (e.open_target.mem_nhds (hseg r hr))
      exact (h1.differentiableAt (by simp)).comp (f := fun r : ℝ =>
        (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin (n + 1)))) r
          (by simpa only [smul_single_one, id] using
            ((differentiableAt_id (𝕜 := ℝ) (x := r)).smul_const
              (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))))
    refine ⟨_, hsm.hasDerivAt, ?_⟩
    have hγ : HasDerivAt (fun u => r + u * tubeSpeed r) (tubeSpeed r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (tubeSpeed r)).const_add r
    have hc := hcurve (γ := fun u => r + u * tubeSpeed r) (t := 0) (by simpa using hr) hγ (by simp)
    set z₀ := e.symm (EuclideanSpace.single 0 (r + 0 * tubeSpeed r))
    have h1 : HasDerivAt (fun u => f (e.symm (EuclideanSpace.single 0 (r + u * tubeSpeed r))))
        (differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z₀ (X z₀)) 0 := by
      let A : ℝ →L[ℝ] ℝ := (differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z₀).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X z₀))
      have hm : HasFDerivAt
          (f ∘ fun u : ℝ => e.symm (EuclideanSpace.single 0 (r + u * tubeSpeed r))) A 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1
          ((hf.1.mdifferentiable (by simp) z₀).hasMFDerivAt.comp (0 : ℝ) hc)
      refine hm.hasDerivAt.congr_deriv ?_
      exact congrArg (differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z₀) (one_smul ℝ (X z₀))
    have h2 := (hsm.hasDerivAt.comp_of_eq (0 : ℝ) hγ (by simp)).unique h1
    rw [mul_comm, h2]
    by_cases hz : IsCriticalPoint (𝓡 (n + 1)) f z₀
    · rw [h.field_eq_zero hz, map_zero]
    · exact (h.2.1 _ hz).le
  have hcont : ContinuousOn F (Icc (-3) d) := fun r hr =>
    let ⟨_, hv, _⟩ := hdF r hr
    hv.continuousAt.continuousWithinAt
  have hF0 : F 0 = f q := by
    have h00 : (EuclideanSpace.single 0 0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by ext l; simp
    simp only [F, h00, heq]
  have hF1 : F (-1) = f p := by simp only [F, hep]
  rcases le_or_gt (-1) s with h1 | h1
  · refine ⟨0, ?_⟩
    rw [hF.map_zero]
    refine lt_of_le_of_lt ?_ hq
    rw [← hF0]
    rcases le_or_gt s 0 with h0 | h0
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv F) (convex_Icc (-1 : ℝ) 0)
        (hcont.mono (Icc_subset_Icc (by norm_num) (by linarith))) (fun r hr => ?_) (fun r hr => ?_)
        ⟨h1, h0⟩ (right_mem_Icc.2 (by norm_num)) h0 <;> rw [interior_Icc] at hr <;>
        obtain ⟨v, hv, hv'⟩ := hdF r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · exact (hv.deriv.symm ▸ hv).hasDerivWithinAt
      · rw [hv.deriv]
        exact nonneg_of_mul_nonneg_right hv' (tubeSpeed_pos_of_mem hr)
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv F) (convex_Icc (0 : ℝ) d)
        (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)) (fun r hr => ?_) (fun r hr => ?_)
        (left_mem_Icc.2 (by linarith)) ⟨h0.le, hs.2⟩ h0.le <;> rw [interior_Icc] at hr <;>
        obtain ⟨v, hv, hv'⟩ := hdF r ⟨by linarith [hr.1], hr.2.le⟩
      · exact (hv.deriv.symm ▸ hv).hasDerivWithinAt
      · rw [hv.deriv]
        nlinarith [tubeSpeed_neg_of_mem ⟨hr.1, hr.2.trans hd⟩]
  -- before the source the axis is an orbit
  set K := 1 / s - s with hKdef
  have hs0 : s ≠ 0 := by linarith
  have hK : 0 < K := by
    have h2 : K = (1 - s * s) / s := by rw [hKdef]; field_simp
    rw [h2]
    exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  set σ : ℝ → ℝ := fun t =>
    (-(K * Real.exp t) - Real.sqrt ((K * Real.exp t) ^ 2 + 4)) / 2 with hσ
  have hσd : ∀ t, HasDerivAt σ (tubeSpeed (σ t)) t ∧ σ t < -1 := fun t => hasDerivAt_axisOrbit hK
  have hσ0 : σ 0 = s := by
    have : Real.sqrt ((K * Real.exp 0) ^ 2 + 4) = -(1 / s + s) := by
      rw [Real.exp_zero, mul_one, Real.sqrt_eq_iff_mul_self_eq (by positivity)
        (by have : 1 / s < 0 := one_div_neg.2 (by linarith); linarith)]
      rw [hKdef]
      field_simp
      ring
    show (-(K * Real.exp 0) - Real.sqrt ((K * Real.exp 0) ^ 2 + 4)) / 2 = s
    rw [this, Real.exp_zero, hKdef]
    ring
  have hσanti : Antitone σ := antitone_of_hasDerivAt_nonpos (fun t => (hσd t).1)
    fun t => (tubeSpeed_neg_of_lt (hσd t).2).le
  have hσbot : Tendsto σ atBot (𝓝 (-1)) := by
    have hu : Tendsto (fun t => K * Real.exp t) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul K
    have hc : ContinuousAt (fun u : ℝ => (-u - Real.sqrt (u ^ 2 + 4)) / 2) 0 := by fun_prop
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 := hc.tendsto.comp hu
    norm_num [h4] at h5
    exact h5
  have hmem : ∀ t ≤ 0, σ t ∈ Icc (-3) d := fun t ht =>
    ⟨hs.1.trans (hσ0 ▸ hσanti ht), by linarith [(hσd t).2]⟩
  have horbit : ∀ t ≤ 0,
      e.symm (EuclideanSpace.single 0 (σ t)) = φ t (e.symm (EuclideanSpace.single 0 s)) := by
    intro t ht
    have hβ : IsMIntegralCurveOn (I := 𝓡 (n + 1)) (fun u => e.symm (EuclideanSpace.single 0 (σ u))) (fun z => X z)
        (Ioo (t - 2) 0) := fun u hu =>
      (hcurve (γ := σ) (hmem u hu.2.le) (hσd u).1 rfl).hasMFDerivWithinAt
    set z₁ := e.symm (EuclideanSpace.single 0 (σ (t - 1)))
    have hγ : IsMIntegralCurve (I := 𝓡 (n + 1)) (fun u => φ (u - (t - 1)) z₁) fun z => X z := by
      simpa [sub_eq_add_neg, Function.comp_def] using (hF.isIntegralCurve z₁).comp_add (-(t - 1))
    have heqOn := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show t - 1 ∈ Ioo (t - 2) 0 by constructor <;> linarith) (h.1.of_le (by simp))
      hβ (hγ.isMIntegralCurveOn _) (by simp [z₁, hF.map_zero])
    have hc1 : ContinuousOn (fun u => e.symm (EuclideanSpace.single 0 (σ u))) (Icc (t - 2) 0) :=
      fun u hu => ((e.continuousAt_symm (hseg _ (hmem u hu.2))).comp
        (f := fun u => (EuclideanSpace.single 0 (σ u) : EuclideanSpace ℝ (Fin (n + 1))))
        ((PiLp.continuous_toLp 2 _).comp (continuous_single 0) |>.continuousAt.comp
          (hσd u).1.continuousAt)).continuousWithinAt
    have hc2 : Continuous fun u => φ (u - (t - 1)) z₁ :=
      hF.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hall := heqOn.of_subset_closure hc1 hc2.continuousOn (Ioo_subset_Icc_self)
      (by rw [closure_Ioo (by linarith)])
    have e0 := hall (show (0 : ℝ) ∈ Icc (t - 2) 0 from ⟨by linarith, le_rfl⟩)
    simp only [hσ0] at e0
    refine (hall (show t ∈ Icc (t - 2) 0 from ⟨by linarith, ht⟩)).trans ?_
    show φ (t - (t - 1)) z₁ = _
    rw [e0, ← hF.map_add]
    congr 2
    ring
  have hev : ∀ᶠ t in atBot, F (σ t) < c := by
    obtain ⟨v, hv, -⟩ := hdF (-1) ⟨by norm_num, by linarith⟩
    exact (hv.continuousAt.tendsto.comp hσbot).eventually (eventually_lt_nhds (hF1 ▸ hp))
  obtain ⟨τ, hτ, hτ0⟩ := (hev.and (eventually_le_atBot (0 : ℝ))).exists
  exact ⟨τ, by rw [← horbit τ hτ0]; exact hτ⟩

/-- A minimum and a saddle of index one below the level `c` are cancelled without changing the
function up from the level, or the sublevel set. -/
theorem exists_cancel_minimum_below (hp : IsLinearZero X p 0) (hp' : IsLinearZero X p' 0)
    (hq : IsLinearZero X q 1) (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q)) (hx'p : Tendsto (fun t => φ t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => φ t x') atTop (𝓝 q)) (hval : f p' < f p) {c : ℝ} (hpc : f p < c)
    (hqc : f q < c) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 (n + 1)) g ∧
      (∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
        IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q) ∧
      (∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → g =ᶠ[𝓝 z] f) ∧
      (∀ z, c ≤ f z → g =ᶠ[𝓝 z] f) ∧ ∀ z, g z < c ↔ f z < c := by
  obtain ⟨e, a, d, he, ha, had, hd, hseg, hep, heq, hlow, hlt, hfield⟩ :=
    exists_branchTube hF h.1 hf.1.continuous hp hq (fun e => zero_ne_one ((e ▸ hp).unique hq))
      (fun e => zero_ne_one ((e ▸ hp').unique hq)) hxp hxq hx'p hx'q hval
  have hfix : ∀ {z}, IsCriticalPoint (𝓡 (n + 1)) f z → ∀ t, φ t z = z := fun hz t =>
    hF.eq_self_of_field_eq_zero h.1 (h.field_eq_zero hz) t
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ ≤ (0 : ℝ), ∀ s ∈ Icc (-3) d,
      f (φ τ (e.symm (EuclideanSpace.single 0 s))) < c := by
    have hall : ∀ᶠ τ in atBot, ∀ s ∈ Icc (-3) d,
        f (φ τ (e.symm (EuclideanSpace.single 0 s))) < c := by
      refine (isCompact_Icc (a := (-3 : ℝ)) (b := d)).induction_on
        (p := fun S => ∀ᶠ τ in atBot, ∀ s ∈ S, f (φ τ (e.symm (EuclideanSpace.single 0 s))) < c)
        (by simp) (fun S S' hS h' => h'.mono fun T hT x hx => hT x (hS hx))
        (fun S S' h1 h2 => by
          filter_upwards [h1, h2] with T hT hT' x hx
          exact hx.elim (hT x) (hT' x))
        fun s hs => ?_
      obtain ⟨τ₀, hτ₀⟩ := (eventually_lt_branchTube h hf hF he ha had hd hseg hep heq hfield hpc
        hqc hs).exists
      have hc : ContinuousAt (fun r : ℝ => f (φ τ₀ (e.symm (EuclideanSpace.single 0 r)))) s :=
        (hf.1.continuous.comp (hF.contMDiff_time τ₀).continuous).continuousAt.comp
          ((e.continuousAt_symm (hseg s hs)).comp
            (f := fun r : ℝ => (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin (n + 1))))
            ((PiLp.continuous_toLp 2 _).comp (continuous_single 0)).continuousAt)
      refine ⟨{r | f (φ τ₀ (e.symm (EuclideanSpace.single 0 r))) < c},
        mem_nhdsWithin_of_mem_nhds (hc.eventually_lt continuousAt_const hτ₀), ?_⟩
      filter_upwards [eventually_le_atBot τ₀] with T hT r hr
      exact (h.monotone_height hF hf.1 _ hT).trans_lt hr
    obtain ⟨τ, hτ, hτ'⟩ := (hall.and (eventually_le_atBot 0)).exists
    exact ⟨τ, hτ', hτ⟩
  set fτ : M → ℝ := fun z => f (φ τ z)
  have hfτs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ fτ := hf.1.comp (hF.contMDiff_time τ)
  have hpos' : ∀ z, ¬IsCriticalPoint (𝓡 (n + 1)) f z →
      0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) fτ z (X z) := fun z hz => by
    refine lt_of_lt_of_eq (h.2.1 (φ τ z) fun hc => hz ?_)
      (hF.differential_eq_of_hasDerivAt hfτs ?_).symm
    · have := hfix hc (-τ)
      rw [hF.neg_apply] at this
      rwa [this]
    · have hd := hF.hasDerivAt_comp (hf.1.mdifferentiable (by simp)) (φ τ z) 0
      rw [hF.map_zero] at hd
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show f (φ τ (φ s z)) = f (φ s (φ τ z))
      rw [← hF.map_add, ← hF.map_add, add_comm]
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fτ ∘ e.symm
  have hFs : ContDiffOn ℝ ∞ F e.target :=
    contMDiffOn_iff_contDiffOn.1
      (hfτs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  set V : Set (EuclideanSpace ℝ (Fin (n + 1))) := e.target ∩ F ⁻¹' Iio c
  have hV : IsOpen V := hFs.continuousOn.isOpen_inter_preimage e.open_target isOpen_Iio
  have hends : ∀ y ∈ e.target, IsCriticalPoint (𝓡 (n + 1)) f (e.symm y) →
      y = EuclideanSpace.single 0 (-1) ∨ y = 0 := fun y hy hc => by
    have hv := hfield y hy
    rw [h.field_eq_zero hc] at hv
    have h0 : tubeField y = 0 := by
      have := differential_mfderiv_symm he hy (tubeField y)
      rwa [hv, map_zero, eq_comm] at this
    have hw : perp y = 0 := by simpa [tubeField, perp_add] using congrArg perp h0
    have hs : tubeSpeed (y 0) = 0 := by
      simpa [tubeField, hw] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w 0) h0
    have hy0 : y = EuclideanSpace.single 0 (y 0) := by
      conv_lhs => rw [← smul_single_add_perp y, hw, add_zero, smul_single_one]
    rcases lt_trichotomy (y 0) 0 with h1 | h1 | h1
    · left
      rcases lt_trichotomy (y 0) (-1) with h2 | h2 | h2
      · exact absurd hs (tubeSpeed_neg_of_lt h2).ne
      · rwa [h2] at hy0
      · exact absurd hs (tubeSpeed_pos_of_mem ⟨h2, h1⟩).ne'
    · right
      rw [hy0, h1]
      ext l
      simp
    · exact absurd hs (tubeSpeed_neg_of_mem ⟨h1, hlt y hy⟩).ne
  have hpos : ∀ y ∈ V, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 →
      0 < fderiv ℝ F y (tubeField y) := fun y hy h1 h2 => by
    have key : fderiv ℝ F y (tubeField y) =
        differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) fτ (e.symm y) (X (e.symm y)) := by
      rw [← hfield y hy.1, ← mfderiv_eq_fderiv]
      simp only [F, differential]
      rw [mfderiv_comp y (hfτs.mdifferentiable (by simp) _)
        ((mdifferentiable_chart he).mdifferentiableAt_symm hy.1)]
      rfl
    exact key.symm ▸ hpos' _ fun hc => (hends y hy.1 hc).elim h1 h2
  have hpcr := h.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
  have hFlow : F (EuclideanSpace.single 0 a) < F (EuclideanSpace.single 0 (-1)) := by
    simp only [F, fτ, Function.comp_apply, hep, hfix hpcr]
    refine lt_of_le_of_lt ?_ hlow
    have := h.monotone_height hF hf.1 (e.symm (EuclideanSpace.single 0 a)) hτ0
    simpa [hF.map_zero] using this
  have hsegV : ∀ s ∈ Icc (-3) d,
      (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin (n + 1))) ∈ V :=
    fun s hs => ⟨hseg s hs, hτ s hs⟩
  obtain ⟨g₀, K, hK, hKV, hpK, hqK, hg₀, hg₀F, hg₀d⟩ :=
    exists_forall_fderiv_ne_zero hV (hFs.mono inter_subset_left) hpos ha had hd hsegV hFlow
  -- the new values in the tube stay below the level
  have hbelow : ∀ y ∈ K, g₀ y < c := by
    obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨0, hqK⟩ (hg₀.continuousOn.mono hKV)
    suffices g₀ m < c from fun y hy => (show g₀ y ≤ g₀ m from hmax hy).trans_lt this
    by_contra! hcm
    refine hg₀d m (hKV hm) (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [hV.mem_nhds (hKV hm)] with y hy
    by_cases hyK : y ∈ K
    · exact hmax hyK
    · rw [hg₀F hyK]; exact (le_of_lt hy.2).trans hcm
  set S : Set M := e.source ∩ fτ ⁻¹' Iio c
  have hS : IsOpen S := e.open_source.inter (isOpen_Iio.preimage hfτs.continuous)
  have heS : ∀ z ∈ S, e z ∈ V := fun z hz => ⟨e.map_source hz.1, by
    show fτ (e.symm (e z)) < c
    rw [e.left_inv hz.1]; exact hz.2⟩
  classical
  set g₁ : M → ℝ := fun z => if z ∈ S then g₀ (e z) else fτ z
  set C : Set M := e.symm '' K
  have hC : IsClosed C :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono fun y hy => (hKV hy).1)).isClosed
  have hCS : C ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.map_target (hKV hy).1, (hKV hy).2⟩
  have hg₁out : ∀ z ∉ C, g₁ z = fτ z := fun z hz => by
    by_cases hzS : z ∈ S
    · simp only [g₁, if_pos hzS]
      rw [hg₀F fun hK' => hz ⟨e z, hK', e.left_inv hzS.1⟩]
      simp [F, e.left_inv hzS.1]
    · exact if_neg hzS
  have hg₁eq : ∀ z, z ∉ C → g₁ =ᶠ[𝓝 z] fτ := fun z hz =>
    eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hz) hg₁out
  have hg₁s : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g₁ := fun z => by
    by_cases hzS : z ∈ S
    · refine (((hg₀.contDiffAt (hV.mem_nhds (heS z hzS))).contMDiffAt).comp z
        (contMDiffAt_of_mem_maximalAtlas he hzS.1)).congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds hzS] with w hw
      exact if_pos hw
    · exact hfτs.contMDiffAt.congr_of_eventuallyEq (hg₁eq z fun hz => hzS (hCS hz))
  have hg₁c : ∀ z ∈ S, ¬IsCriticalPoint (𝓡 (n + 1)) g₁ z := fun z hz hc => by
    refine hg₀d (e z) (heS z hz) ?_
    have hev : g₁ ∘ e.symm =ᶠ[𝓝 (e z)] g₀ := by
      filter_upwards [hV.mem_nhds (heS z hz)] with w hw
      simp only [g₁, Function.comp_apply]
      rw [if_pos ⟨e.map_target hw.1, hw.2⟩, e.right_inv hw.1]
    rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv,
      mfderiv_comp (e z) (by rw [e.left_inv hz.1]; exact hc.1)
      ((mdifferentiable_chart he).mdifferentiableAt_symm (e.map_source hz.1))]
    rw [e.left_inv hz.1, hc.2]
    exact ContinuousLinearMap.ext fun _ => rfl
  set g : M → ℝ := fun z => g₁ (φ (-τ) z)
  have hgeq : ∀ z, φ (-τ) z ∉ C → g =ᶠ[𝓝 z] f := fun z hz => by
    have h1 := (hg₁eq _ hz).comp_tendsto ((hF.contMDiff_time (-τ)).continuous.tendsto z)
    filter_upwards [h1] with w hw
    show g₁ (φ (-τ) w) = f w
    refine Eq.trans hw ?_
    simp only [Function.comp_apply, fτ, hF.apply_neg]
  have hiff : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
      IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q := fun z => by
    by_cases hz : φ (-τ) z ∈ C
    · refine iff_of_false (fun hc => hg₁c _ (hCS hz) ?_) fun ⟨hcr, h1, h2⟩ => ?_
      · exact (MorseTransfer.isCriticalPoint_comp_iff
          (hF.isLocalDiffeomorph_time (-τ) z) (hg₁s.mdifferentiable (by simp) _)).1 hc
      · rw [hfix hcr] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rcases hends _ (hKV hy).1 hcr with h3 | h3 <;> rw [h3] at h1 h2
        exacts [h1 hep, h2 heq]
    · rw [isCriticalPoint_iff_of_eventuallyEq (hgeq z hz)]
      refine ⟨fun hc => ⟨hc, ?_, ?_⟩, fun hc => hc.1⟩ <;> intro heq' <;> subst heq'
      · exact hz (by rw [hfix hc]; exact ⟨_, hpK, hep⟩)
      · exact hz (by rw [hfix hc]; exact ⟨_, hqK, heq⟩)
  have hnear : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → g =ᶠ[𝓝 z] f := fun z hc => hgeq z fun hz =>
    hg₁c _ (hCS hz) ((MorseTransfer.isCriticalPoint_comp_iff
      (hF.isLocalDiffeomorph_time (-τ) z) (hg₁s.mdifferentiable (by simp) _)).1 hc)
  refine ⟨g, ⟨hg₁s.comp (hF.contMDiff_time (-τ)), fun z hc =>
    (hf.2 z ((hiff z).1 hc).1).congr_of_eventuallyEq (hnear z hc)⟩, hiff, hnear,
    fun z hz => hgeq z fun hzC => ?_, fun z => ?_⟩
  · have : f (φ τ (φ (-τ) z)) < c := (hCS hzC).2
    rw [hF.apply_neg] at this
    exact this.not_ge hz
  · by_cases hz : φ (-τ) z ∈ C
    · obtain ⟨y, hy, hyz⟩ := id hz
      have h2 : f (φ τ (φ (-τ) z)) < c := (hCS hz).2
      rw [hF.apply_neg] at h2
      refine iff_of_true ?_ h2
      show g₁ (φ (-τ) z) < c
      simp only [g₁]
      rw [if_pos (hCS hz), ← hyz, e.right_inv (hKV hy).1]
      exact hbelow y hy
    · rw [(hgeq z hz).eq_of_nhds]

end HandleCalculus.Cerf
