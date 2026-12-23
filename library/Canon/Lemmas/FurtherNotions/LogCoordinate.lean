/-
The logarithm of a function as a coordinate of a Riemann surface.
-/
import Canon.Lemmas.FurtherNotions.DeterminationPotential
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The logarithm as a coordinate

Near a point `c` at which `m = 1` and `dm ≠ 0` the function `log m` is a coordinate.  Its inverse
`σ` turns statements about a Riemann surface near `c` into statements about the plane near `0`.

## Main results

* `FurtherNotions.LogCoordinate.exists_coordinate`: the inverse `σ`.
* `FurtherNotions.LogCoordinate.im_sub_lt`: for a primitive `W` of `L`, with `Re L (0) = 0` and
  `Im L' (0) > 0`, the function `Im W - Re ζ Im L` has a strict local maximum at `0`.
* `FurtherNotions.LogCoordinate.eventually_im_sub_lt`: the same on a Riemann surface.
* `FurtherNotions.LogCoordinate.eventuallyEq_of_cosh_eq`: a function is determined by its hyperbolic
  cosine and the sign of the imaginary part of its derivative at a zero.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion ColoredJones
open FurtherNotions.DeterminationPotential
open scoped Topology Manifold ContDiff Real

namespace FurtherNotions.LogCoordinate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The logarithm has the value `0` at `c` and is continuous there. -/
theorem tendsto_log {m : X → ℂ} {c : X} (hc : c ∈ logRegularSet m) (hm : m c = 1) :
    Tendsto (fun q => Complex.log (m q)) (𝓝 c) (𝓝 0) := by
  set φ := chartAt ℂ c
  have hcs : c ∈ φ.source := mem_chart_source ℂ c
  have h1 : ContinuousAt (fun q => (m ∘ φ.symm) (φ q)) c :=
    ContinuousAt.comp (g := m ∘ φ.symm) hc.1.continuousAt (φ.continuousAt hcs)
  have h2 : ContinuousAt m c := h1.congr (by
    filter_upwards [φ.open_source.mem_nhds hcs] with q hq
    simp [φ.left_inv hq])
  simpa [ContinuousAt, hm] using h2.clog (by simp [hm])

variable [IsManifold 𝓘(ℂ) ω X]

/-- **The coordinate.** Near a point `c` with `m c = 1` and `dm ≠ 0` the function `log m` has an
inverse `σ`, and `df = (df / dlog m) dlog m` for every function `f`. -/
theorem exists_coordinate {m : X → ℂ} {c : X} (hc : c ∈ logRegularSet m) (hm : m c = 1) :
    ∃ σ : ℂ → X, σ 0 = c ∧ ContinuousAt σ 0 ∧ (∀ᶠ q in 𝓝 c, σ (Complex.log (m q)) = q) ∧
      ∀ᶠ ζ in 𝓝 0, m (σ ζ) = Complex.exp ζ ∧ ∀ (f : X → ℂ) (a : ℂ),
        HasDerivAt (f ∘ (chartAt ℂ (σ ζ)).symm) a (chartAt ℂ (σ ζ) (σ ζ)) →
          HasDerivAt (f ∘ σ) (a / dlog m (σ ζ)) ζ := by
  obtain ⟨hf, h0, hd⟩ := id hc
  set φ := chartAt ℂ c
  set f : ℂ → ℂ := m ∘ φ.symm
  have hcs : c ∈ φ.source := mem_chart_source ℂ c
  have hfc : f (φ c) = 1 := by simp [f, φ, hm]
  set G : ℂ → ℂ := fun z => Complex.log (f z)
  have h1 : f (φ c) ∈ Complex.slitPlane := by rw [hfc]; exact Complex.one_mem_slitPlane
  have hG' : HasDerivAt G (deriv f (φ c)) (φ c) := by
    simpa [G, hfc] using hf.differentiableAt.hasDerivAt.clog h1
  have hGs : HasStrictDerivAt G (deriv f (φ c)) (φ c) := hG'.deriv ▸ (hf.clog h1).hasStrictDerivAt
  have hGe := hGs.hasStrictFDerivAt_equiv hd
  set e := hGe.toOpenPartialHomeomorph G
  have he : ∀ z, e z = G z := fun z => congrFun hGe.toOpenPartialHomeomorph_coe z
  have hes : φ c ∈ e.source := hGe.mem_toOpenPartialHomeomorph_source
  have hec : e (φ c) = 0 := by simp [he, G, hfc]
  have hsymm : ContinuousAt e.symm 0 := hec ▸ e.continuousAt_symm (e.map_source hes)
  have hsymm0 : e.symm 0 = φ c := by rw [← hec, e.left_inv hes]
  set σ : ℂ → X := fun ζ => φ.symm (e.symm ζ)
  have hσ0 : σ 0 = c := by simp only [σ, hsymm0, φ.left_inv hcs]
  have hσ : ContinuousAt σ 0 :=
    ContinuousAt.comp (by rw [hsymm0]; exact φ.continuousAt_symm (φ.map_source hcs)) hsymm
  have hgood : ∀ᶠ ζ in 𝓝 0, ζ ∈ e.target ∧ e.symm ζ ∈ φ.target ∧ σ ζ ∈ logRegularSet m ∧
      AnalyticAt ℂ f (e.symm ζ) ∧ deriv f (e.symm ζ) ≠ 0 ∧ f (e.symm ζ) ∈ Complex.slitPlane := by
    have h2 : ∀ᶠ z in 𝓝 (φ c), z ∈ φ.target ∧ AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧
        f z ∈ Complex.slitPlane :=
      Filter.Eventually.and (φ.open_target.mem_nhds (φ.map_source hcs))
        (hf.eventually_analyticAt.and ((hf.deriv.continuousAt.eventually_ne hd).and
          (hf.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1))))
    have h3 : Tendsto e.symm (𝓝 0) (𝓝 (φ c)) := hsymm0 ▸ hsymm
    filter_upwards [e.open_target.mem_nhds (hec ▸ e.map_source hes), h3.eventually h2,
      hσ.eventually ((isOpen_logRegularSet m).mem_nhds (hσ0.symm ▸ hc))] with ζ h4 h5 h6
    exact ⟨h4, h5.1, h6, h5.2⟩
  have hexp : ∀ᶠ ζ in 𝓝 0, m (σ ζ) = Complex.exp ζ := hgood.mono fun ζ hζ => by
    have h2 := e.right_inv hζ.1
    rw [he] at h2
    rw [← h2, Complex.exp_log (Complex.slitPlane_ne_zero hζ.2.2.2.2.2)]
    exact congrArg m (by simp only [σ, h2])
  refine ⟨σ, hσ0, hσ, ?_, ?_⟩
  · filter_upwards [φ.open_source.mem_nhds hcs,
      (φ.continuousAt hcs).preimage_mem_nhds (e.open_source.mem_nhds hes)] with q hq hqe
    have h2 : Complex.log (m q) = e (φ q) := by rw [he]; simp [G, f, φ.left_inv hq]
    simp only [σ, h2, e.left_inv hqe, φ.left_inv hq]
  · filter_upwards [hgood, hexp.eventually_nhds] with ζ ⟨ht, hφt, ⟨hqa, hq0, hqd⟩, hfa, hfd, hfs⟩ hx
    refine ⟨hx.self_of_nhds, ?_⟩
    set q := σ ζ
    have hqs : q ∈ φ.source := φ.map_target hφt
    have hφq : φ q = e.symm ζ := φ.right_inv hφt
    -- the chart at `q` along `σ`
    obtain ⟨d, hT⟩ : ∃ d, HasDerivAt (fun ζ => chartAt ℂ q (σ ζ)) d ζ := by
      have h2 := analyticAt_chartAt_comp_symm (mem_chart_source ℂ q) hqs
      rw [hφq] at h2
      have h3 : HasDerivAt e (deriv f (e.symm ζ) / f (e.symm ζ)) (e.symm ζ) :=
        (hfa.differentiableAt.hasDerivAt.clog hfs).congr_of_eventuallyEq (.of_forall he)
      have h4 := e.hasDerivAt_symm ht (div_ne_zero hfd (Complex.slitPlane_ne_zero hfs)) h3
      exact ⟨_, h2.differentiableAt.hasDerivAt.comp ζ h4⟩
    have hcomp : ∀ (g : X → ℂ) (a : ℂ), HasDerivAt (g ∘ (chartAt ℂ q).symm) a (chartAt ℂ q q) →
        HasDerivAt (g ∘ σ) (a * d) ζ := fun g a hg => by
      refine (HasDerivAt.comp ζ hg hT).congr_of_eventuallyEq ?_
      have hσc : ContinuousAt σ ζ := (φ.continuousAt_symm hφt).comp (e.continuousAt_symm ht)
      filter_upwards [hσc.preimage_mem_nhds
        ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))] with w hw
      simp [(chartAt ℂ q).left_inv hw]
    have hd1 : dlog m q * d = 1 := by
      have h2 := (hcomp m _ hqa.differentiableAt.hasDerivAt).unique
        ((Complex.hasDerivAt_exp ζ).congr_of_eventuallyEq hx)
      have h3 : dlog m q = deriv (m ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) / m q := by
        have : (m ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) = m q := by simp
        rw [← this]
        rfl
      rw [h3, div_mul_eq_mul_div, h2, ← hx.self_of_nhds, div_self hq0]
    intro g a hg
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hd1]
    exact hcomp g a hg

/-- For a primitive `W` of a function `L` with `Re L (0) = 0` and `Im L' (0) > 0` the function
`Im W - Re ζ Im L` has a strict local maximum at `0`. -/
theorem im_sub_lt {L W : ℂ → ℂ} {τ : ℂ} (hW : ∀ᶠ ζ in 𝓝 0, HasDerivAt W (L ζ) ζ)
    (hL : AnalyticAt ℂ L 0) (h0 : (L 0).re = 0) (hτ : HasDerivAt L τ 0) (hpos : 0 < τ.im) :
    ∀ᶠ ζ in 𝓝[≠] 0, (W ζ).im - ζ.re * (L ζ).im < (W 0).im := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ ζ ∈ ball (0 : ℂ) r, HasDerivAt W (L ζ) ζ ∧
      HasDerivAt L (deriv L ζ) ζ ∧ ‖deriv L ζ - τ‖ < τ.im / 4 := by
    refine Metric.eventually_nhds_iff_ball.1 (hW.and ((hL.eventually_analyticAt.mono fun ζ h =>
      h.differentiableAt.hasDerivAt).and ?_))
    have h1 := hL.deriv.continuousAt.eventually (ball_mem_nhds (deriv L 0) (div_pos hpos four_pos))
    rw [hτ.deriv] at h1
    exact h1.mono fun ζ h => by simpa [dist_eq_norm] using h
  have hlin : ∀ z ∈ ball (0 : ℂ) r, ‖L z - L 0 - τ * z‖ ≤ τ.im / 4 * ‖z‖ := fun z hz => by
    have h1 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => L z - τ * z) (f' := fun z => deriv L z - τ) (C := τ.im / 4)
      (fun z hz => by
        simpa using ((hball z hz).2.1.fun_sub ((hasDerivAt_id' z).const_mul τ)).hasDerivWithinAt)
      (fun z hz => (hball z hz).2.2.le) (mem_ball_self hr) hz
    simpa [sub_right_comm] using h1
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds _ hr] with ζ hζ hne
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hζ
  -- the function along the segment from `0` to `ζ`
  set g : ℝ → ℝ := fun t => (W (t * ζ)).im - t * ζ.re * (L (t * ζ)).im
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g ((L (t * ζ)).re * ζ.im -
      t * ζ.re * (deriv L (t * ζ) * ζ).im) t := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hball _ (hmem t ht)
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1.comp t h3)
    have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h2.comp t h3)
    refine (h4.sub (((hasDerivAt_id t).mul_const ζ.re).mul h5)).congr_deriv ?_
    simp
    ring
  have hanti : StrictAntiOn g (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    rw [(hg t ht').deriv]
    set z := (t : ℂ) * ζ
    have hz : ‖z‖ = t * ‖ζ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    have h1 := (Complex.abs_re_le_norm _).trans (hlin z (hmem t ht'))
    have h2 := (hball z (hmem t ht')).2.2.le
    have h3 : (L z).re * ζ.im - t * ζ.re * (deriv L z * ζ).im =
        -(τ.im * t * ‖ζ‖ ^ 2) + ((L z - L 0 - τ * z).re * ζ.im -
          t * ζ.re * ((deriv L z - τ) * ζ).im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [h0, z]
      ring
    have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 hne
    have h4 : |(L z - L 0 - τ * z).re * ζ.im| ≤ τ.im / 4 * (t * ‖ζ‖) * ‖ζ‖ := by
      rw [abs_mul, ← hz]
      exact mul_le_mul h1 (Complex.abs_im_le_norm ζ) (abs_nonneg _) (by positivity)
    have h5 : |t * ζ.re * ((deriv L z - τ) * ζ).im| ≤ t * ‖ζ‖ * (τ.im / 4 * ‖ζ‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht'.1]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ζ) ht'.1)
        ((Complex.abs_im_le_norm _).trans ?_) (abs_nonneg _) (by have := ht'.1; positivity)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have h6 : 0 < τ.im * t * ‖ζ‖ ^ 2 := by have := ht.1; positivity
    rw [h3]
    have h7 := (abs_le.1 h4).2
    have h8 := (abs_le.1 h5).1
    nlinarith
  have h := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa [g] using h

/-- The same on a Riemann surface: for a primitive `W` of `L dlog m`, with `Re L = 0` and
`Im (dL / dlog m) > 0` at a point `c` over `m = 1`, the function `Im W - log |m| Im L` has a strict
local maximum at `c`. -/
theorem eventually_im_sub_lt {m L L' W : X → ℂ} {c : X} (hc : c ∈ logRegularSet m) (hm : m c = 1)
    (hW : ∀ᶠ q in 𝓝 c, HasDerivAt (W ∘ (chartAt ℂ q).symm) (L q * dlog m q) (chartAt ℂ q q))
    (hL : ∀ᶠ q in 𝓝 c, HasDerivAt (L ∘ (chartAt ℂ q).symm) (L' q) (chartAt ℂ q q))
    (h0 : (L c).re = 0) (hpos : 0 < (L' c / dlog m c).im) :
    ∀ᶠ q in 𝓝[≠] c, (W q).im - Real.log ‖m q‖ * (L q).im < (W c).im := by
  obtain ⟨σ, hσ0, hσ, hinv, hζ⟩ := exists_coordinate hc hm
  have hσ' : Tendsto σ (𝓝 0) (𝓝 c) := hσ0 ▸ hσ
  have h1 : ∀ᶠ ζ in 𝓝 0, HasDerivAt (L ∘ σ) (L' (σ ζ) / dlog m (σ ζ)) ζ := by
    filter_upwards [hζ, hσ'.eventually hL] with ζ h1 h2 using h1.2 _ _ h2
  have h2 : ∀ᶠ ζ in 𝓝 0, HasDerivAt (W ∘ σ) ((L ∘ σ) ζ) ζ := by
    filter_upwards [hζ, hσ'.eventually hW, hσ'.eventually ((isOpen_logRegularSet m).mem_nhds hc)]
      with ζ h1 h2 ⟨_, h3, h4⟩
    have h5 : dlog m (σ ζ) ≠ 0 := div_ne_zero h4 (by simpa using h3)
    exact (h1.2 _ _ h2).congr_deriv (mul_div_cancel_right₀ _ h5)
  have h3 := im_sub_lt h2 (Complex.analyticAt_iff_eventually_differentiableAt.2
    (h1.mono fun ζ h => h.differentiableAt)) (by simp [hσ0, h0]) h1.self_of_nhds (by rwa [hσ0])
  rw [eventually_nhdsWithin_iff] at h3 ⊢
  filter_upwards [hinv, (tendsto_log hc hm).eventually h3] with q h4 h5 hq
  have h6 := h5 fun h7 => hq (by rw [mem_singleton_iff, ← h4, h7, hσ0])
  simpa [h4, hσ0, Complex.log_re] using h6

/-- Near a common zero a function is determined by its hyperbolic cosine and the sign of the
imaginary part of its derivative there. -/
theorem eventuallyEq_of_cosh_eq {L L' : ℂ → ℂ} {τ τ' : ℂ} (hL : AnalyticAt ℂ L 0)
    (hL' : AnalyticAt ℂ L' 0) (h0 : L 0 = 0) (h0' : L' 0 = 0)
    (h : ∀ᶠ ζ in 𝓝 0, Complex.cosh (L ζ) = Complex.cosh (L' ζ)) (hτ : HasDerivAt L τ 0)
    (hτ' : HasDerivAt L' τ' 0) (hpos : 0 < τ.im) (hpos' : 0 < τ'.im) : L =ᶠ[𝓝 0] L' := by
  have hsmall : ∀ᶠ ζ in 𝓝 0, |(L ζ).im| < π / 2 ∧ |(L' ζ).im| < π / 2 := by
    have h1 : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 → f 0 = 0 → ∀ᶠ ζ in 𝓝 0, |(f ζ).im| < π / 2 :=
      fun hf hf0 => (Complex.continuous_im.continuousAt.comp hf.continuousAt).abs.eventually
        (gt_mem_nhds (by simpa [hf0] using half_pos Real.pi_pos))
    exact (h1 hL h0).and (h1 hL' h0')
  have hexp : ∀ a b : ℂ, |a.im| < π / 2 → |b.im| < π / 2 → Complex.exp a = Complex.exp b → a = b :=
    fun a b ha hb he => by
      have hπ := Real.pi_pos
      rw [abs_lt] at ha hb
      rw [← Complex.log_exp (x := a) (by linarith) (by linarith), he,
        Complex.log_exp (by linarith) (by linarith)]
  have hor : ∀ᶠ ζ in 𝓝 0, L ζ = L' ζ ∨ L ζ + L' ζ = 0 := by
    filter_upwards [h, hsmall] with ζ hζ ⟨h1, h2⟩
    have e : (Complex.exp (L ζ) - Complex.exp (L' ζ)) *
        (1 - Complex.exp (-L ζ) * Complex.exp (-L' ζ)) = 0 := by
      have e1 : Complex.exp (L ζ) * Complex.exp (-L ζ) = 1 := by rw [← Complex.exp_add]; simp
      have e2 : Complex.exp (L' ζ) * Complex.exp (-L' ζ) = 1 := by rw [← Complex.exp_add]; simp
      rw [Complex.cosh, Complex.cosh] at hζ
      linear_combination 2 * hζ - Complex.exp (-L' ζ) * e1 + Complex.exp (-L ζ) * e2
    rcases mul_eq_zero.1 e with h3 | h3
    · exact Or.inl (hexp _ _ h1 h2 (sub_eq_zero.1 h3))
    · refine Or.inr ?_
      have h4 : Complex.exp (L ζ) = Complex.exp (-L' ζ) := by
        have e1 : Complex.exp (L ζ) * Complex.exp (-L ζ) = 1 := by rw [← Complex.exp_add]; simp
        linear_combination Complex.exp (L ζ) * h3 + Complex.exp (-L' ζ) * e1
      rw [hexp _ _ h1 (by simpa using h2) h4, neg_add_cancel]
  rcases (hL.fun_add hL').eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · have h2 := (hτ.fun_add hτ').unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h1)
    have h3 := congrArg Complex.im h2
    simp only [Complex.add_im, Complex.zero_im] at h3
    linarith
  · rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1, hor] with ζ h2 h3
    rcases eq_or_ne ζ 0 with rfl | hne
    · rw [h0, h0']
    · exact h3.resolve_right (h2 hne)

end FurtherNotions.LogCoordinate

end
