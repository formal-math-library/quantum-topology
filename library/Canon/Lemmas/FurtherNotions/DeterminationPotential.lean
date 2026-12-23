/-
Small sheets on which `log ℓ dlog m` has a primitive.
-/
import Canon.ColoredJones.NonperturbativeRecursion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Primitives on small sheets

Around a point at which `log m` is a coordinate and `ℓ` is holomorphic and not zero there are
sheets on which `log m` takes the values in a disc.  So the form `log ℓ dlog m` has a primitive
there.

## Main results

* `FurtherNotions.DeterminationPotential.hasDerivAt_log`: a continuous logarithm has the differential
  `df / f`.
* `FurtherNotions.DeterminationPotential.exists_determination`: the sheet and the primitive.
* `FurtherNotions.DeterminationPotential.hasFDerivAt_log_mul_im`: the differential of `log |m| Im log ℓ`
  where `m = 1`.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion ColoredJones
open scoped Topology Manifold ContDiff Real

namespace FurtherNotions.DeterminationPotential

/-- A continuous logarithm of a differentiable function is differentiable. -/
theorem hasDerivAt_of_exp {g h : ℂ → ℂ} {h' z : ℂ} (hg : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, Complex.exp (g w) = h w) (hh : HasDerivAt h h' z) :
    HasDerivAt g (h' / h z) z := by
  have h0 : h z ≠ 0 := he.self_of_nhds ▸ Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun w => Complex.log (h w / h z) + g z) (h' / h z) z := by
    simpa [h0] using ((hh.div_const (h z)).clog (by simp [h0])).add_const (g z)
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ w in 𝓝 z, |(g w - g z).im| < π := by
    have : ContinuousAt (fun w => |(g w - g z).im|) z :=
      (Complex.continuous_im.continuousAt.comp (hg.sub continuousAt_const)).abs
    exact this.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [he, h2] with w hw hw'
  rw [abs_lt] at hw'
  rw [← hw, ← he.self_of_nhds, ← Complex.exp_sub, Complex.log_exp hw'.1 hw'.2.le, sub_add_cancel]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A continuous logarithm of a holomorphic function `f` on an open set has the differential
`df / f`. -/
theorem hasDerivAt_log {f L : X → ℂ} {s : Set X} (hs : IsOpen s) (hL : ContinuousOn L s)
    (he : ∀ q ∈ s, Complex.exp (L q) = f q) {p : X} (hp : p ∈ s)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) :
    HasDerivAt (L ∘ (chartAt ℂ p).symm) (dlog f p) (chartAt ℂ p p) := by
  have hc := (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
  have hp' : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ p p), (chartAt ℂ p).symm z ∈ s :=
    hc.eventually (hs.mem_nhds (by rwa [hp']))
  have h2 : ContinuousAt (L ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    ContinuousAt.comp (by rw [hp']; exact hL.continuousAt (hs.mem_nhds hp)) hc
  exact hasDerivAt_of_exp h2 (h1.mono fun z hz => he _ hz) hf.differentiableAt.hasDerivAt

variable [IsManifold 𝓘(ℂ) ω X]

/-- The change between two preferred charts is analytic. -/
theorem analyticAt_chartAt_comp_symm {p q x : X} (hp : x ∈ (chartAt ℂ p).source)
    (hq : x ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ p ∘ (chartAt ℂ q).symm) (chartAt ℂ q x) := by
  have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ p ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' (chartAt ℂ p).source) :=
    contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right
  exact ((contMDiffOn_iff_contDiffOn.1 h1).contDiffAt
    (((chartAt ℂ q).isOpen_inter_preimage_symm (chartAt ℂ p).open_source).mem_nhds
      ⟨(chartAt ℂ q).map_source hq, by rwa [mem_preimage, (chartAt ℂ q).left_inv hq]⟩)).analyticAt

/-- A function that is analytic in one preferred chart is so in the others. -/
theorem analyticAt_of_chart {f : X → ℂ} {p q : X} (hq : q ∈ (chartAt ℂ p).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p q)) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := by
  have h1 := analyticAt_chartAt_comp_symm hq (mem_chart_source ℂ q)
  have h2 : (chartAt ℂ p ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) = chartAt ℂ p q := by simp
  refine (AnalyticAt.comp (h2 ▸ hf) h1).congr ?_
  filter_upwards [((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).eventually
    ((chartAt ℂ p).open_source.mem_nhds (by simpa using hq))] with z hz
  simp [(chartAt ℂ p).left_inv hz]

/-- The points where `log m` is a coordinate form an open set. -/
theorem isOpen_logRegularSet (m : X → ℂ) : IsOpen (logRegularSet m) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨hf, h0, hd⟩ := hp
  set f := m ∘ (chartAt ℂ p).symm
  have hfp : f (chartAt ℂ p p) = m p := by simp [f]
  have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ p p), AnalyticAt ℂ f z ∧ f z ≠ 0 ∧ deriv f z ≠ 0 :=
    hf.eventually_analyticAt.and ((hf.continuousAt.eventually_ne (by rwa [hfp])).and
      (hf.deriv.continuousAt.eventually_ne hd))
  filter_upwards [((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).eventually h1,
    (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q ⟨ha, hne, hder⟩ hq
  refine ⟨analyticAt_of_chart hq ha, by simpa [f, (chartAt ℂ p).left_inv hq] using hne,
    fun h => hder ?_⟩
  have h2 := analyticAt_chartAt_comp_symm (mem_chart_source ℂ q) hq
  have h3 : (chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) = chartAt ℂ q q := by
    simp [(chartAt ℂ p).left_inv hq]
  have h4 : HasDerivAt (m ∘ (chartAt ℂ q).symm) 0
      ((chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p q)) := by
    rw [h3, ← h]
    exact (analyticAt_of_chart hq ha).differentiableAt.hasDerivAt
  have h5 := h4.comp _ h2.differentiableAt.hasDerivAt
  rw [zero_mul] at h5
  refine (h5.congr_of_eventuallyEq ?_).deriv
  filter_upwards [((chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hq)).eventually
    ((chartAt ℂ q).open_source.mem_nhds (by
      rw [(chartAt ℂ p).left_inv hq]; exact mem_chart_source ℂ q))] with z hz
  simp [f, (chartAt ℂ q).left_inv hz]

/-- Every point where `log m` is a coordinate and `ℓ` is holomorphic and not zero lies on a small
sheet, with either logarithm given there, on which `log ℓ dlog m` has a primitive. -/
theorem exists_determination {m ℓ : X → ℂ} {p : X} (hp : p ∈ logRegularSet m)
    (hℓ : AnalyticAt ℂ (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) (hℓ0 : ℓ p ≠ 0) {u v : ℂ}
    (hu : Complex.exp u = m p) (hv : Complex.exp v = ℓ p) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ (D : Determination m ℓ) (W : X → ℂ), D.sheet ⊆ U ∧ u ∈ D.range ∧ D.point u = p ∧
      D.logL p = v ∧ W p = 0 ∧ ∀ q ∈ D.sheet,
        HasDerivAt (W ∘ (chartAt ℂ q).symm) (D.logL q * dlog m q) (chartAt ℂ q q) := by
  obtain ⟨hf, h0, hd⟩ := id hp
  set φ := chartAt ℂ p
  set f : ℂ → ℂ := m ∘ φ.symm
  set h : ℂ → ℂ := ℓ ∘ φ.symm
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hfp : f (φ p) = m p := by simp [f, φ]
  have hhp : h (φ p) = ℓ p := by simp [h, φ]
  set G : ℂ → ℂ := fun z => Complex.log (f z / m p) + u
  have hG : AnalyticAt ℂ G (φ p) :=
    ((hf.div_const (c := m p)).clog (by simp [hfp, h0])).add analyticAt_const
  have hG' : HasDerivAt G (deriv f (φ p) / m p) (φ p) := by
    simpa [G, hfp, h0] using
      ((hf.differentiableAt.hasDerivAt.div_const (m p)).clog (by simp [hfp, h0])).add_const u
  have hGs : HasStrictDerivAt G (deriv f (φ p) / m p) (φ p) := hG'.deriv ▸ hG.hasStrictDerivAt
  have hGe := hGs.hasStrictFDerivAt_equiv (div_ne_zero hd h0)
  set e := hGe.toOpenPartialHomeomorph G
  have he : ∀ z, e z = G z := fun z => congrFun hGe.toOpenPartialHomeomorph_coe z
  have hes : φ p ∈ e.source := hGe.mem_toOpenPartialHomeomorph_source
  have hep : e (φ p) = u := by simp [he, G, hfp, h0]
  set ψ : OpenPartialHomeomorph X ℂ := φ ≫ₕ e
  have hψs : p ∈ ψ.source := ⟨hps, hes⟩
  have hψ : ∀ q, ψ q = G (φ q) := fun q => he (φ q)
  have hψp : ψ p = u := hep
  have hgood : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∈ U ∩ logRegularSet m ∧
      (AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧ f z / m p ∈ Complex.slitPlane) ∧
      AnalyticAt ℂ h z ∧ h z / ℓ p ∈ Complex.slitPlane := by
    have h1 : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∈ U ∩ logRegularSet m :=
      (φ.continuousAt_symm (φ.map_source hps)).eventually (by
        rw [φ.left_inv hps]
        exact inter_mem hU ((isOpen_logRegularSet m).mem_nhds hp))
    have h2 : ∀ k : ℂ → ℂ, ∀ b : ℂ, ContinuousAt k (φ p) → k (φ p) = b → b ≠ 0 →
        ∀ᶠ z in 𝓝 (φ p), k z / b ∈ Complex.slitPlane := fun k b hk hkb hb =>
      (hk.div_const b).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simp [hkb, hb]))
    exact h1.and ((hf.eventually_analyticAt.and ((hf.deriv.continuousAt.eventually_ne hd).and
      (h2 f _ hf.continuousAt hfp h0))).and
        (hℓ.eventually_analyticAt.and (h2 h _ hℓ.continuousAt hhp hℓ0)))
  have hback : ∀ᶠ w in 𝓝 u, w ∈ ψ.target ∧ e.symm w ∈ φ.target ∧
      φ.symm (e.symm w) ∈ U ∩ logRegularSet m ∧ (AnalyticAt ℂ f (e.symm w) ∧
      deriv f (e.symm w) ≠ 0 ∧ f (e.symm w) / m p ∈ Complex.slitPlane) ∧
      AnalyticAt ℂ h (e.symm w) ∧ h (e.symm w) / ℓ p ∈ Complex.slitPlane := by
    have h2 : Tendsto e.symm (𝓝 u) (𝓝 (φ p)) := by
      have := e.continuousAt_symm (e.map_source hes)
      rwa [ContinuousAt, e.left_inv hes, hep] at this
    exact Filter.Eventually.and (ψ.open_target.mem_nhds (hψp ▸ ψ.map_source hψs))
      (h2.eventually (Filter.Eventually.and (φ.open_target.mem_nhds (φ.map_source hps)) hgood))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hback
  set B := ball u r
  have hBt : B ⊆ ψ.target := fun w hw => (hball w hw).1
  have hsymm : ∀ w, ψ.symm w = φ.symm (e.symm w) := fun w => rfl
  have hsheet : IsOpen (ψ.symm '' B) := ψ.symm.isOpen_image_of_subset_source isOpen_ball hBt
  have hψB : ∀ q ∈ ψ.symm '' B, q ∈ ψ.source ∧ ψ q ∈ B ∧ ψ.symm (ψ q) = q := by
    rintro q ⟨w, hw, rfl⟩
    exact ⟨ψ.map_target (hBt hw), by rwa [ψ.right_inv (hBt hw)], by rw [ψ.right_inv (hBt hw)]⟩
  have hexp : ∀ q ∈ ψ.symm '' B, Complex.exp (ψ q) = m q := by
    rintro q ⟨w, hw, rfl⟩
    obtain ⟨-, ht, -, ⟨-, -, hs⟩, -⟩ := hball w hw
    rw [hψ, hsymm, φ.right_inv ht, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs),
      hu, div_mul_cancel₀ _ h0]
    rfl
  set g : ℂ → ℂ := fun w => Complex.log (h (e.symm w) / ℓ p) + v
  have hg : DifferentiableOn ℂ g B := fun w hw => by
    obtain ⟨-, -, -, ⟨hfa, hfd, hfs⟩, hha, hhs⟩ := hball w hw
    have ht : w ∈ e.target := (hball w hw).1.1
    have hfw : f (e.symm w) ≠ 0 := fun h => Complex.slitPlane_ne_zero hfs (by rw [h, zero_div])
    have h1 : HasDerivAt e (deriv f (e.symm w) / m p / (f (e.symm w) / m p)) (e.symm w) := by
      have := (hfa.differentiableAt.hasDerivAt.div_const (m p)).clog hfs |>.add_const u
      exact this.congr_of_eventuallyEq (.of_forall he)
    have h2 := e.hasDerivAt_symm ht
      (div_ne_zero (div_ne_zero hfd h0) (div_ne_zero hfw h0)) h1
    exact (((hha.differentiableAt.comp w h2.differentiableAt).div_const _).clog hhs
      |>.add_const _).differentiableWithinAt
  obtain ⟨F, hF₀, hF⟩ := hg.isExactOn_ball.with_val_at u 0
  have hlog : ∀ q ∈ ψ.symm '' B, g (ψ q) = Complex.log (ℓ q / ℓ p) + v := by
    rintro q ⟨w, hw, rfl⟩
    rw [ψ.right_inv (hBt hw)]
    rfl
  have hgc : ContinuousOn g B := hg.continuousOn
  have hψc : ContinuousOn ψ (ψ.symm '' B) := ψ.continuousOn.mono fun q hq => (hψB q hq).1
  have hreg : ψ.symm '' B ⊆ U ∩ logRegularSet m := by
    rintro q ⟨w, hw, rfl⟩
    exact (hball w hw).2.2.1
  refine ⟨{
    sheet := ψ.symm '' B
    isOpen_sheet := hsheet
    isSimplyConnected_sheet := by
      have := (convex_ball u r).contractibleSpace ⟨u, mem_ball_self hr⟩
      have hsc : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible _
      exact (ψ.symm.homeomorphOfImageSubsetSource hBt rfl).symm.toHomotopyEquiv.simplyConnectedSpace
    sheet_regular := hreg.trans inter_subset_right
    exists_log := ⟨ψ, hψc, ψ.injOn.mono fun q hq => (hψB q hq).1, hexp⟩
    logL := fun q => Complex.log (ℓ q / ℓ p) + v
    continuousOn_logL :=
      (hgc.comp hψc fun q hq => (hψB q hq).2.1).congr fun q hq => (hlog q hq).symm
    exp_logL := by
      rintro q ⟨w, hw, rfl⟩
      have hs : ℓ (ψ.symm w) / ℓ p ∈ Complex.slitPlane := (hball w hw).2.2.2.2.2
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs), hv,
        div_mul_cancel₀ _ hℓ0]
    range := B
    isOpen_range := isOpen_ball
    isConnected_range := (convex_ball _ _).isConnected ⟨_, mem_ball_self hr⟩
    point := ψ.symm
    continuousOn_point := ψ.continuousOn_symm.mono hBt
    point_mem := fun w hw => ⟨mem_image_of_mem _ hw, by
      rw [← hexp _ (mem_image_of_mem _ hw), ψ.right_inv (hBt hw)]⟩ },
    F ∘ ψ, hreg.trans inter_subset_left, mem_ball_self hr, ?_, ?_, ?_, fun q hq => ?_⟩
  · show ψ.symm u = p
    rw [← hψp, ψ.left_inv hψs]
  · show Complex.log (ℓ p / ℓ p) + v = v
    simp [hℓ0]
  · rw [Function.comp_apply, hψp, hF₀]
  · have h1 := hasDerivAt_log hsheet hψc hexp hq (hreg hq).2.1
    have h2 : HasDerivAt F (Complex.log (ℓ q / ℓ p) + v)
        ((ψ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)) := by
      have h3 : (ψ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) = ψ q := by simp
      rw [h3, ← hlog q hq]
      exact hF _ (hψB q hq).2.1
    exact h2.comp _ h1

/-- At a point of the sheet over `m = 1` the function `log |m| Im log ℓ` has the differential
`Im log ℓ · Re dlog m`. -/
theorem hasFDerivAt_log_mul_im {m ℓ : X → ℂ} (D : Determination m ℓ) {c : X} (hc : c ∈ D.sheet)
    (hm : m c = 1) (hℓ : AnalyticAt ℂ (ℓ ∘ (chartAt ℂ c).symm) (chartAt ℂ c c)) :
    HasFDerivAt (𝕜 := ℝ) (fun z => Real.log ‖m ((chartAt ℂ c).symm z)‖ *
        (D.logL ((chartAt ℂ c).symm z)).im)
      ((D.logL c).im • Complex.reCLM ∘L
        (ContinuousLinearMap.toSpanSingleton ℂ (dlog m c)).restrictScalars ℝ) (chartAt ℂ c c) := by
  have h1 : (m ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) = 1 := by simp [hm]
  have h2 : HasDerivAt (fun z => Complex.log (m ((chartAt ℂ c).symm z))) (dlog m c)
      (chartAt ℂ c c) :=
    (D.sheet_regular hc).1.differentiableAt.hasDerivAt.clog
      (by rw [h1]; exact Complex.one_mem_slitPlane)
  have h3 := Complex.reCLM.hasFDerivAt.comp _ (h2.hasFDerivAt.restrictScalars ℝ)
  have h4 := Complex.imCLM.hasFDerivAt.comp _
    ((hasDerivAt_log D.isOpen_sheet D.continuousOn_logL D.exp_logL hc hℓ).hasFDerivAt.restrictScalars ℝ)
  refine ((h3.mul h4).congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [Complex.log_re]
  · ext w
    simp [hm]

end FurtherNotions.DeterminationPotential

end
