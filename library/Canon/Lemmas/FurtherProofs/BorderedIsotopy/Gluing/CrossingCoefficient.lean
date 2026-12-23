/-
The coefficients of two twisted charts at a crossing.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.CrossingCoefficient
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.TwistAgreement
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ChartEquation

/-!
# The coefficients at a crossing

Far along an end a chart of a story reads along a constant and the projection is the coordinate.
So its coefficients there only depend on the constant, on the exponential map near it and on the
twist near the point of the strip.  Where the twists of two stories agree, so do the coefficients.

## Main results

* `BorderedFloer.Isotopy.FlatChartData.static_eq`: the coefficients of two charts agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedRiemannSurface BorderedFloer.Strips
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Isotopy.FlatChartData

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H₀ : AnalyticBorderedDiagram Z} {T T' : Twist H₀}
  {hT : IsConnected (H₀.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H₀.puncture} ∪ H₀.betaSet ∪ T.support)ᶜ}
  {hf : ∀ a ∈ H₀.alphaSet, a ∈ T.bot 0 '' H₀.betaSet → a ∉ T.support}
  {hT' : IsConnected (H₀.alphaSet ∪ T'.support)ᶜ ∧
    IsConnected ({H₀.puncture} ∪ H₀.betaSet ∪ T'.support)ᶜ}
  {hf' : ∀ a ∈ H₀.alphaSet, a ∈ T'.bot 0 '' H₀.betaSet → a ∉ T'.support}
  {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {c : OpenPartialHomeomorph H₀.Surface ℂ} {V : Set H₀.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H₀.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData ⟨H₀, T, hT, hf⟩ c V J U₀ F U₁ c₀ E ρ A W χ R)
  {P' B' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H₀.Surface} {U₀' : Set P'}
  {F' : B' → ℂ → ℂ} {U₁' : Set B'} {c₀' : P' × B'} {E' : ℂ → ℂ → ℂ} {ρ' : ℝ} {A' : ℝ × ℝ → ℂ}
  {W' : Set (ℝ × ℝ)} {χ' : ℝ × ℝ → ℝ} {R' : ℝ}
  (h' : FlatChartData ⟨H₀, T', hT', hf'⟩ c V J' U₀' F' U₁' c₀' E' ρ' A' W' χ' R')
include h h'

/-- The equations of two charts agree where the twists and the structures do and nothing is
deformed. -/
theorem equation_eq {x x' : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hx' : x' ∈ strip ∩ W')
    (hxx : x'.1 = x.1) (hR : R < |x.2|) (hR' : R' < |x'.2|)
    (hagree : ∀ᶠ y in 𝓝 (toC x), T' (y + (toC x' - toC x)) = T y) {q : P × B} (hq : q.2 ∈ U₁)
    {q' : P' × B'} (hq' : q'.2 ∈ U₁') (hJ : J' q'.1 = J q.1) (w : Fin 1 → ℂ) :
    equationLead (H := ⟨H₀, T', hT', hf'⟩) c J' F' x' (q', w) =
        equationLead (H := ⟨H₀, T, hT, hf⟩) c J F x (q, w) ∧
      equationTerm (H := ⟨H₀, T', hT', hf'⟩) c J' F' x' (q', w) =
        equationTerm (H := ⟨H₀, T, hT, hf⟩) c J F x (q, w) := by
  have hid : ∀ {G : ℂ → ℂ} {y : ℂ}, G =ᶠ[𝓝 y] id → G y = y ∧
      fderiv ℝ G y = ContinuousLinearMap.id ℝ ℂ ∧ wirtingerBar G y = 0 := fun hev =>
    ⟨hev.self_of_nhds, by rw [hev.fderiv_eq, fderiv_id], by
      rw [(wirtinger_congr hev).2]
      exact (wirtinger_of_differentiableAt differentiableAt_id).2⟩
  obtain ⟨hF, hd, hw⟩ := hid (h.model_id x hx hR _ hq)
  obtain ⟨hF', hd', hw'⟩ := hid (h'.model_id x' hx' hR' _ hq')
  have h0 : T' (toC x') = T (toC x) := by simpa using hagree.self_of_nhds
  have hre : (toC x').re = (toC x).re := by simpa [Complex.equivRealProdCLM_symm_apply] using hxx
  have hlead : twistedCoeff T' c (J' q'.1) F' x' (q'.2, w) =
      twistedCoeff T c (J q.1) F x (q.2, w) := by
    simp only [twistedCoeff, hF, hF']
    rw [deformedCoeff_of_holomorphic c _ hw, deformedCoeff_of_holomorphic c _ hw', hF, hF',
      (Twist.pull_eq_of_eq h0).2, hJ, hre]
  have halong : driftAlong T' c F' x' (q'.2, w) = driftAlong T c F x (q.2, w) := by
    simp only [driftAlong, Twist.driftCoeff, hF, hF', hd, hd', Twist.drift_eq_of_agree hagree]
  exact ⟨hlead, by simp only [equationTerm, twistedTerm, halong, hlead]⟩

/-- **The coefficients of two charts agree** where the maps are constant with one value, the twists
agree and nothing is deformed, if the exponential maps agree near the constant. -/
theorem static_eq {x x' : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hx' : x' ∈ strip ∩ W') (hxx : x'.1 = x.1)
    (hR : R < |x.2|) (hR' : R' < |x'.2|)
    (hagree : ∀ᶠ y in 𝓝 (toC x), T' (y + (toC x' - toC x)) = T y) {a : ℂ}
    (hax : ∀ᶠ w in 𝓝[strip ∩ W] x, A w = a) (hax' : ∀ᶠ w in 𝓝[strip ∩ W'] x', A' w = a)
    (hχ : χ x = 1) (hχ' : χ' x' = 1) {r : ℝ} (hr : r ≤ ρ) (hr' : r ≤ ρ')
    (hE : ∀ w ∈ ball (0 : ℂ) r, E' a w = E a w) {q : P × B} (hq : q.2 ∈ U₁) {q' : P' × B'}
    (hq' : q'.2 ∈ U₁') (hJ : J' q'.1 = J q.1) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 r) :
    chartLead (H := ⟨H₀, T', hT', hf'⟩) c J' F' E' A' χ' c₀' x' (q', v) =
        chartLead (H := ⟨H₀, T, hT, hf⟩) c J F E A χ c₀ x (q, v) ∧
      chartZero (H := ⟨H₀, T', hT', hf'⟩) c J' F' E' A' W' χ' x' (q', v) =
        chartZero (H := ⟨H₀, T, hT, hf⟩) c J F E A W χ x (q, v) := by
  have hvρ : v ∈ ball (0 : Fin 1 → ℂ) ρ := ball_subset_ball hr hv
  have hvρ' : v ∈ ball (0 : Fin 1 → ℂ) ρ' := ball_subset_ball hr' hv
  have hAx := hax.self_of_nhdsWithin hx
  have hAx' := hax'.self_of_nhdsWithin hx'
  have hfr : ∀ w ∈ ball (0 : Fin 1 → ℂ) r, ∀ s : ℝ, frame s * scalarEquiv w ∈ ball (0 : ℂ) r :=
    fun w hw s => mem_ball_zero_iff.2 (by rw [norm_frame_mul]; exact mem_ball_zero_iff.1 hw)
  have hP : fibreChart E' A' x' =ᶠ[𝓝 v] fibreChart E A x :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun w hw => by
      simp [fibreChart, hAx, hAx', hxx, hE _ (hfr w hw x.1)]
  have hg : fderiv ℝ (fun s => scalarEquiv.symm (E' a (frame s * scalarEquiv v))) x.1 =
      fderiv ℝ (fun s => scalarEquiv.symm (E a (frame s * scalarEquiv v))) x.1 :=
    Filter.EventuallyEq.fderiv_eq
      (Eventually.of_forall fun s : ℝ => congrArg scalarEquiv.symm (hE _ (hfr v hv s)))
  obtain ⟨hj, hb⟩ := h.equation_eq h' hx hx' hxx hR hR' hagree hq hq' hJ (fibreChart E A x v)
  obtain ⟨e1, e2⟩ := extend_of_one (c₀ := c₀) (z := (q, v))
    (a := pullLead (fibreChart E A) (equationLead (H := ⟨H₀, T, hT, hf⟩) c J F))
    (b := pulledZero (H := ⟨H₀, T, hT, hf⟩) c J F E A W) hχ fun w => (h.pullLead_facts hx hvρ).1 w
  obtain ⟨e1', e2'⟩ := extend_of_one (c₀ := c₀') (z := (q', v))
    (a := pullLead (fibreChart E' A') (equationLead (H := ⟨H₀, T', hT', hf'⟩) c J' F'))
    (b := pulledZero (H := ⟨H₀, T', hT', hf'⟩) c J' F' E' A' W') hχ'
    fun w => (h'.pullLead_facts hx' hvρ').1 w
  refine ⟨(e1'.trans ?_).trans e1.symm, (e2'.trans ?_).trans e2.symm⟩
  · simp only [pullLead, hP.fderiv_eq, hj, hP.eq_of_nhds]
  · simp only [pulledZero, Pi.add_apply, pullZero, pullTerm, hP.fderiv_eq, hj, hb,
      h.toFlatChartData.fderivWithin_fibreChart_static hx hax hvρ,
      h'.toFlatChartData.fderivWithin_fibreChart_static hx' hax' hvρ', hg, hxx, hP.eq_of_nhds]

end BorderedFloer.Isotopy.FlatChartData
