/-
The coefficients of the equation of nearby twisted maps in one chart of the source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PulledTerm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.TwistedLead
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# The equation in one chart

In a chart of the source a map near a given map `A` is a section in fibre coordinates along it,
and the equation of a twisted curve on the source deformed by a model of the projection, for a
family of structures, becomes an equation on the strip with smooth coefficients.  Cut off to the
standard one outside the chart, these coefficients are smooth on the whole strip, static far up and
down, and at the undeformed parameter a complex structure.

## Main definitions

* `BorderedFloer.Isotopy.equationLead`, `BorderedFloer.Isotopy.equationTerm`: the coefficients for
  a family of structures.
* `BorderedFloer.Isotopy.chartLead`, `BorderedFloer.Isotopy.chartZero`: the coefficients in the
  fibre coordinates, cut off.

## Main results

* `BorderedFloer.Isotopy.FlatChartData.isSmoothStripCoeff`: smooth static coefficients.
* `BorderedFloer.Isotopy.FlatChartData.chartLead_sq`: at the undeformed parameter.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedRiemannSurface
open StableMappingClass.Moduli BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {P B : Type*}

/-- The leading coefficient of maps that the twist makes follow one of the paths `J` on a source
with projection `F`, the parameters being that of the path and that of the projection. -/
def equationLead (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.LeadCoeff 1 (P × B) :=
  fun x z => twistedCoeff H.twist c (J z.1.1) F x (z.1.2, z.2)

/-- The term of order zero of their equation. -/
def equationTerm (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.ZeroCoeff 1 (P × B) :=
  fun x z => twistedTerm H.twist c (J z.1.1) F x (z.1.2, z.2)

/-- The leading coefficient in fibre coordinates, cut off by `χ`. -/
def chartLead (c : OpenPartialHomeomorph H.Surface ℂ) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (F : B → ℂ → ℂ) (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (χ : ℝ × ℝ → ℝ) (c₀ : P × B) :
    TR.LeadCoeff 1 (P × B) :=
  extendLead χ c₀ (pullLead (fibreChart E A) (equationLead c J F))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The term of order zero in fibre coordinates within `W`. -/
def pulledZero (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ)
    (W : Set (ℝ × ℝ)) : TR.ZeroCoeff 1 (P × B) :=
  pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F) +
    pullTerm (fibreChart E A) (equationTerm c J F)

/-- The term of order zero in fibre coordinates within `W`, cut off by `χ`. -/
def chartZero (c : OpenPartialHomeomorph H.Surface ℂ) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (F : B → ℂ → ℂ) (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ) :
    TR.ZeroCoeff 1 (P × B) :=
  extendZero χ (pulledZero c J F E A W)

variable (H) in
/-- A chart of the source read in a flat chart, for twisted maps: far up and down the twist is
static and the identity near the map, and nothing is deformed. -/
structure FlatChartData (c : OpenPartialHomeomorph H.Surface ℂ) (V : Set H.Surface)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (U₀ : Set P) (F : B → ℂ → ℂ) (U₁ : Set B)
    (c₀ : P × B) (E : ℂ → ℂ → ℂ) (ρ : ℝ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ)
    (R : ℝ) : Prop extends
    Strips.FlatChartData H.toAnalyticBorderedDiagram c V J U₀ F U₁ c₀ E ρ A W χ R where
  /-- Beyond `R` the twist is static. -/
  height_le : H.twist.height ≤ R
  /-- Far up it is the identity near the map. -/
  twist_top : ∀ x ∈ strip ∩ W, R < x.2 → ∀ᶠ a in 𝓝 (c.symm (A x)), ∀ z, H.twist.top z a = a
  /-- So far down. -/
  twist_bot : ∀ x ∈ strip ∩ W, x.2 < -R → ∀ᶠ a in 𝓝 (c.symm (A x)), ∀ z, H.twist.bot z a = a
  /-- Far up and down nothing is deformed. -/
  model_id : ∀ x ∈ strip ∩ W, R < |x.2| → ∀ b ∈ U₁, F b =ᶠ[𝓝 (toC x)] id

namespace FlatChartData

variable {c : OpenPartialHomeomorph H.Surface ℂ} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R)
include h

/-- The leading coefficient for the family is smooth. -/
theorem contDiffOn_equationLead : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (P × B) × (Fin 1 → ℂ) => equationLead c J F q.1 q.2)
    ((strip ∩ W) ×ˢ (U₀ ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
  contDiffOn_twistedCoeff H.twist h.mem_maximalAtlas h.smooth_family h.smooth_model
    h.smooth_structure h.re_mem

/-- So is the term of order zero. -/
theorem contDiffOn_equationTerm : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (P × B) × (Fin 1 → ℂ) => equationTerm c J F q.1 q.2)
    ((strip ∩ W) ×ˢ (U₀ ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
  contDiffOn_twistedTerm H.twist h.mem_maximalAtlas h.smooth_family h.smooth_model
    h.smooth_structure h.re_mem

/-- Far up and down the coefficients depend on the abscissa alone. -/
theorem equation_static {x y : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hy : y ∈ strip ∩ W) (hxy : x.1 = y.1)
    (hR : R < x.2 ∧ R < y.2 ∨ x.2 < -R ∧ y.2 < -R) {q : (P × B) × (Fin 1 → ℂ)} (hq : q.1.2 ∈ U₁) :
    equationLead c J F x q = equationLead c J F y q ∧
      equationTerm c J F x q = equationTerm c J F y q := by
  have hx2 : (toC x).re = x.1 ∧ (toC x).im = x.2 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hy2 : (toC y).re = y.1 ∧ (toC y).im = y.2 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have habs : R < |x.2| ∧ R < |y.2| := by
    rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans_le (le_abs_self _), h2.trans_le (le_abs_self _)⟩
    · constructor <;> linarith [neg_abs_le x.2, neg_abs_le y.2]
  have hF : ∀ z ∈ strip ∩ W, R < |z.2| → F q.1.2 (toC z) = toC z ∧
      fderiv ℝ (F q.1.2) (toC z) = ContinuousLinearMap.id ℝ ℂ ∧
        wirtingerBar (F q.1.2) (toC z) = 0 := fun z hz hRz => by
    have hev := h.model_id z hz hRz _ hq
    refine ⟨hev.self_of_nhds, by rw [hev.fderiv_eq, fderiv_id], ?_⟩
    rw [(wirtinger_congr hev).2]
    exact (wirtinger_of_differentiableAt differentiableAt_id).2
  obtain ⟨hFx, hdx, hwx⟩ := hF x hx habs.1
  obtain ⟨hFy, hdy, hwy⟩ := hF y hy habs.2
  have hle := h.height_le
  have him : H.twist.height < (toC x).im ∧ H.twist.height < (toC y).im ∨
      (toC x).im < -H.twist.height ∧ (toC y).im < -H.twist.height := by
    rw [hx2.2, hy2.2]
    exact hR.imp (fun h => ⟨hle.trans_lt h.1, hle.trans_lt h.2⟩)
      fun h => ⟨h.1.trans_le (neg_le_neg hle), h.2.trans_le (neg_le_neg hle)⟩
  have hre : (toC x).re = (toC y).re := by rw [hx2.1, hy2.1, hxy]
  have hT : H.twist (toC x) = H.twist (toC y) := H.twist.apply_eq_of_re_eq hre
    (him.imp (fun h => ⟨h.1.le, h.2.le⟩) fun h => ⟨h.1.le, h.2.le⟩)
  have hlead : equationLead c J F x q = equationLead c J F y q := by
    simp only [equationLead, twistedCoeff, hFx, hFy]
    rw [deformedCoeff_of_holomorphic c _ hwx, deformedCoeff_of_holomorphic c _ hwy, hFx, hFy,
      (Twist.congr_facts hT).2, hx2.1, hy2.1, hxy]
  have hdrift : H.twist.drift (toC x) = H.twist.drift (toC y) :=
    funext fun a => Twist.drift_eq_of_re_eq hre him a
  have halong : driftAlong H.twist c F x (q.1.2, q.2) = driftAlong H.twist c F y (q.1.2, q.2) := by
    simp only [driftAlong, Twist.driftCoeff, hFx, hFy, hdx, hdy, hdrift]
  have hlead' : twistedCoeff H.twist c (J q.1.1) F x (q.1.2, q.2) =
    twistedCoeff H.twist c (J q.1.1) F y (q.1.2, q.2) := hlead
  exact ⟨hlead, by simp only [equationTerm, twistedTerm, halong, hlead']⟩

/-- The reference parameter gives complex structures turning one upwards. -/
theorem pullLead_facts {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    (∀ w, pullLead (fibreChart E A) (equationLead c J F) x (c₀, v)
        (pullLead (fibreChart E A) (equationLead c J F) x (c₀, v) w) = -w) ∧
      0 < (pullLead (fibreChart E A) (equationLead c J F) x (c₀, v) (fun _ => 1) 0).im := by
  obtain ⟨-, hP⟩ := h.fibre_facts
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  obtain ⟨-, h2, h3, h4⟩ := hE _ (fibreChart_mem hK hA hx hv)
  obtain ⟨hinv, hmem⟩ := hP x hx v hv
  have hhol := h.holomorphic x hx
  have hre := h.re_mem _ h.isOpen_param.2.2.2 x hx
  have hJ := H.twist.pull_mem (F c₀.2 (toC x)) (disjoint_empty _)
    (show J c₀.1 ∈ H.structuresSplitOver ∅ from
      ⟨h.split.1, fun s hs => ⟨(h.split.2 s hs).1, fun a ha => absurd ha (notMem_empty a)⟩⟩)
  have hsq : ∀ w, equationLead c J F x (c₀, fibreChart E A x v)
      (equationLead c J F x (c₀, fibreChart E A x v) w) = -w :=
    deformedCoeff_sq h.mem_maximalAtlas hJ.1 hhol hre hmem
  refine ⟨pullLead_sq hinv hsq, pullLead_fibreChart_pos h2 h4 h3 hsq ?_⟩
  exact deformedCoeff_pos h.mem_maximalAtlas ⟨_, hJ⟩ hhol hre hmem
    (h.oriented _ (c.map_target hmem))

/-- Where the map is constant near `x` the pulled back term depends on the abscissa alone. -/
theorem pulledZero_congr_static {x y : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hy : y ∈ strip ∩ W)
    (hxy : x.1 = y.1) {a : ℂ} (hax : ∀ᶠ z in 𝓝[strip ∩ W] x, A z = a)
    (hay : ∀ᶠ z in 𝓝[strip ∩ W] y, A z = a) {z : (P × B) × (Fin 1 → ℂ)}
    (hz : z.2 ∈ ball 0 ρ)
    (hj : equationLead c J F x (z.1, fibreChart E A x z.2) =
      equationLead c J F y (z.1, fibreChart E A x z.2))
    (hb : equationTerm c J F x (z.1, fibreChart E A x z.2) =
      equationTerm c J F y (z.1, fibreChart E A x z.2)) :
    pulledZero c J F E A W x z = pulledZero c J F E A W y z := by
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  have hAx : A x = a := hax.self_of_nhdsWithin hx
  have hfib : fibreChart E A x = fibreChart E A y := funext fun η => by
    simp only [fibreChart, hAx, hay.self_of_nhdsWithin hy, hxy]
  set g : ℝ → (Fin 1 → ℂ) := fun s => scalarEquiv.symm (E a (frame s * scalarEquiv z.2))
  have hg : DifferentiableAt ℝ g x.1 := by
    have hd := (hE _ (fibreChart_mem hK hA hx hz)).2.1
    rw [hAx] at hd
    exact scalarEquiv.symm.differentiableAt.comp x.1 (hd.comp x.1
      (((contDiff_frame.differentiable (by simp)) x.1).mul_const _))
  have hD : ∀ w ∈ strip ∩ W, w.1 = x.1 → (∀ᶠ z in 𝓝[strip ∩ W] w, A z = a) →
      fderivWithin ℝ (fun w => fibreChart E A w z.2) (strip ∩ W) w =
        (fderiv ℝ g x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    intro w hw hw1 hev
    have hev' : (fun w => fibreChart E A w z.2) =ᶠ[𝓝[strip ∩ W] w] g ∘ Prod.fst :=
      hev.mono fun u hu => by simp [fibreChart, g, hu]
    rw [hev'.fderivWithin_eq_of_mem hw]
    exact ((hw1 ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x.1) w.1).comp w
      hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn w hw)
  simp only [pulledZero, Pi.add_apply, pullZero, pullTerm, hD x hx rfl hax, hD y hy hxy.symm hay,
    hj, hb, ← hfib]

/-- Far up and down the coefficients of the chart are static. -/
theorem pulled_static {x y : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hy : y ∈ strip ∩ W) (hxy : x.1 = y.1)
    (hR : R < x.2 ∧ R < y.2 ∨ x.2 < -R ∧ y.2 < -R) {z : (P × B) × (Fin 1 → ℂ)}
    (hz : z ∈ (U₀ ×ˢ U₁) ×ˢ ball 0 ρ) :
    pullLead (fibreChart E A) (equationLead c J F) x z =
        pullLead (fibreChart E A) (equationLead c J F) y z ∧
      pulledZero c J F E A W x z = pulledZero c J F E A W y z := by
  obtain ⟨a, hax, hay⟩ : ∃ a, (∀ᶠ z in 𝓝[strip ∩ W] x, A z = a) ∧
      ∀ᶠ z in 𝓝[strip ∩ W] y, A z = a := by
    rcases hR with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · obtain ⟨a, -, ha⟩ := h.static_top
      refine ⟨a, ?_, ?_⟩ <;>
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds (by assumption))] with w hw hw'
        exact ha w hw hw'
    · obtain ⟨a, -, ha⟩ := h.static_bot
      refine ⟨a, ?_, ?_⟩ <;>
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds (by assumption))] with w hw hw'
        exact ha w hw hw'
  have hfib : fibreChart E A x = fibreChart E A y := funext fun η => by
    simp only [fibreChart, hax.self_of_nhdsWithin hx, hay.self_of_nhdsWithin hy, hxy]
  have hj : ∀ w, equationLead c J F x (z.1, w) = equationLead c J F y (z.1, w) ∧
      equationTerm c J F x (z.1, w) = equationTerm c J F y (z.1, w) := fun w =>
    h.equation_static hx hy hxy hR (q := (z.1, w)) hz.1.2
  exact ⟨by simp only [pullLead, hfib, hj],
    h.pulledZero_congr_static hx hy hxy hax hay hz.2 (hj _).1 (hj _).2⟩

/-- **Constant maps.**  Where the map is a constant at which the twist does not drift and that the
coordinates fix, the equation of the zero section is pulled back to zero. -/
theorem pulledZero_eq_zero {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hR : R < |x.2|) {a : ℂ}
    (hconst : ∀ᶠ y in 𝓝[strip ∩ W] x, A y = a) (ha : E a 0 = a)
    (hdrift : H.twist.drift (toC x) (c.symm a) = 0) {q : P × B} (hq : q.2 ∈ U₁) :
    pulledZero c J F E A W x (q, 0) = 0 := by
  have hval : scalarEquiv (fibreChart E A x 0) = a := by
    rw [scalarEquiv_fibreChart, hconst.self_of_nhdsWithin hx]
    simp [ha]
  have h0 : H.twist.driftCoeff c (toC x, a) = 0 := by
    show (_ : ℂ →L[ℝ] ℂ).comp (H.twist.drift (toC x) (c.symm a)) = 0
    rw [hdrift]
    exact ContinuousLinearMap.comp_zero _
  have halong : driftAlong H.twist c F x (q.2, fibreChart E A x 0) = 0 := by
    simp only [driftAlong, (h.model_id x hx hR _ hq).self_of_nhds, id_eq, hval, h0,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hterm : equationTerm c J F x (q, fibreChart E A x 0) = 0 := by
    simp [equationTerm, twistedTerm, halong]
  rw [pulledZero, Pi.add_apply, Pi.add_apply, pullZero_fibreChart_eq_zero hx hconst ha, pullTerm,
    hterm, map_zero, add_zero]

/-- **The coefficients are smooth and static.** -/
theorem isSmoothStripCoeff :
    TR.IsSmoothStripCoeff (U₀ ×ˢ U₁) ρ (R + 1) (chartLead c J F E A χ c₀)
      (chartZero c J F E A W χ) := by
  obtain ⟨hPs, hP⟩ := h.fibre_facts
  obtain ⟨hU₀, hU₁, hc₀, hc₁⟩ := h.isOpen_param
  have hT : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      fibreChart E A x v ∈ scalarEquiv ⁻¹' c.target := fun x hx v hv => (hP x hx v hv).2
  have hinv : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      (fderiv ℝ (fibreChart E A x) v).IsInvertible := fun x hx v hv => (hP x hx v hv).1
  have hW : ∀ {y : ℝ × ℝ}, y ∈ strip → χ y ≠ 0 → y ∈ strip ∩ W := fun hy hne =>
    ⟨hy, h.cutoff.2.2 ⟨subset_tsupport _ hne, hy⟩⟩
  refine isSmoothStripCoeff_extend h.isOpen_part h.cutoff.1 h.cutoff.2.1 h.cutoff.2.2
    (show c₀ ∈ U₀ ×ˢ U₁ from ⟨hc₀, hc₁⟩) (fun x hx v hv => (h.pullLead_facts hx hv).1)
    (fun x hx v hv => (h.pullLead_facts hx hv).2) (hU₀.prod hU₁) h.radius_pos
    (contDiffOn_pullLead h.uniqueDiffOn isOpen_ball hPs hinv hT h.contDiffOn_equationLead)
    ((contDiffOn_pullZero h.uniqueDiffOn isOpen_ball hPs hinv hT h.contDiffOn_equationLead).add
      (contDiffOn_pullTerm h.uniqueDiffOn isOpen_ball hPs hinv hT h.contDiffOn_equationTerm))
    (fun s hs t ht => ?_) (fun s hs t ht => ?_) fun x hx hR hne q hq => ?_
  · have hχ := (h.cutoff_static s hs).1 t (by linarith)
    refine ⟨hχ, fun hne z hz => ?_⟩
    have hne' : χ (s, t) ≠ 0 := hχ ▸ hne
    exact h.pulled_static (hW ⟨hs, trivial⟩ hne') (hW ⟨hs, trivial⟩ hne) rfl
      (.inl ⟨show R < t by linarith, show R < R + 1 by linarith⟩) hz
  · have hχ := (h.cutoff_static s hs).2 t (by linarith)
    refine ⟨hχ, fun hne z hz => ?_⟩
    have hne' : χ (s, t) ≠ 0 := hχ ▸ hne
    exact h.pulled_static (hW ⟨hs, trivial⟩ hne') (hW ⟨hs, trivial⟩ hne) rfl
      (.inr ⟨show t < -R by linarith, show -(R + 1) < -R by linarith⟩) hz
  · have hx' := hW hx hne
    have hR' : R < |x.2| := by linarith
    have him : (toC x).im = x.2 := by simp [Complex.equivRealProdCLM_symm_apply]
    rcases lt_abs.1 hR' with h0 | h0
    · obtain ⟨a, ha, hAa⟩ := h.static_top
      refine h.pulledZero_eq_zero hx' hR' ?_ ha (Twist.drift_eq_zero_of_top
        (him ▸ h.height_le.trans_lt h0) (hAa x hx' h0 ▸ h.twist_top x hx' h0).self_of_nhds) hq.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds h0)] with y hy hy'
      exact hAa y hy hy'
    · obtain ⟨a, ha, hAa⟩ := h.static_bot
      have h0' : x.2 < -R := by linarith
      refine h.pulledZero_eq_zero hx' hR' ?_ ha (Twist.drift_eq_zero_of_bot
        (him ▸ h0'.trans_le (neg_le_neg h.height_le))
        (hAa x hx' h0' ▸ h.twist_bot x hx' h0').self_of_nhds) hq.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds h0')] with y hy hy'
      exact hAa y hy hy'

/-- At the reference parameter the leading coefficient is a complex structure that turns one
upwards. -/
theorem chartLead_sq {x : ℝ × ℝ} (hx : x ∈ strip) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    (∀ w, chartLead c J F E A χ c₀ x (c₀, v) (chartLead c J F E A χ c₀ x (c₀, v) w) = -w) ∧
      0 < (chartLead c J F E A χ c₀ x (c₀, v) (fun _ => 1) 0).im :=
  extendLead_sq (a := pullLead (fibreChart E A) (equationLead c J F)) (c₀ := c₀) (W := W) (ρ := ρ)
    h.cutoff.2.1 h.cutoff.2.2 (fun _ hx _ hv => (h.pullLead_facts hx hv).1)
    (fun _ hx _ hv => (h.pullLead_facts hx hv).2) hx hv

end FlatChartData

end BorderedFloer.Isotopy
