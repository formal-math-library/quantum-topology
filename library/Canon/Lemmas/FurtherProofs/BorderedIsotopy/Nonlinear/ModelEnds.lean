/-
The coefficients of a model along a decaying field, at the ends of the strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelEnds
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelFamily
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# A model at the ends of its strips

Beyond the height of a model the cut-off of a chart is either one, and then the centre is constant
there and fixed by the exponential map, or zero.  In the first case the term of order zero turns a
vector by `-π / 2`, the speed of the frame, in the second by `π / 2`.  So along a field that decays
with its derivative the linearised coefficients of every chart are those of a model operator.

## Main results

* `BorderedFloer.Isotopy.CurveModel.zero_end_of_cutoff_one`,
  `BorderedFloer.Isotopy.CurveModel.exists_zero_angle`: the term of order zero at an end.
* `BorderedFloer.Isotopy.CurveModel.isModelCoeff_lead_zero`: the linearised coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

open Linear

private theorem le_abs_mul_add_one {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    r ≤ |ε * (r + 1)| := by
  rw [abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul]
  linarith [le_abs_self (r + 1)]

/-- **No drift at the ends.**  Far up and down, near the value of the map, the twist adds no term of
order zero. -/
theorem FlatChartData.eventually_equationTerm_eq_zero {k : ℕ} {Z : PointedMatchedCircle k}
    {H : TwistedDiagram Z} {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {c : OpenPartialHomeomorph H.Surface ℂ}
    {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ}
    {U₁ : Set B} {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)}
    {χ : ℝ × ℝ → ℝ} {R : ℝ} (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R) {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ W) (hR : R < |x.2|) {q : P × B} (hq : q.2 ∈ U₁) :
    ∀ᶠ z in 𝓝 (q, (0 : Fin 1 → ℂ)), equationTerm c J F x (z.1, fibreChart E A x z.2) = 0 := by
  have him : (Complex.equivRealProdCLM.symm x).im = x.2 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have h0 : (0 : Fin 1 → ℂ) ∈ ball (0 : Fin 1 → ℂ) ρ := mem_ball_self h.radius_pos
  obtain ⟨hinv, hmem⟩ := h.fibre_facts.2 x hx 0 h0
  -- near the value of the map the twist does not drift
  have hdrift : ∀ᶠ a in 𝓝 (c.symm (A x)),
      H.twist.drift (Complex.equivRealProdCLM.symm x) a = 0 := by
    rcases lt_abs.1 hR with h1 | h1
    · filter_upwards [h.twist_top x hx h1] with a ha
      exact Twist.drift_eq_zero_of_top (him ▸ h.height_le.trans_lt h1) ha
    · filter_upwards [h.twist_bot x hx (by linarith)] with a ha
      exact Twist.drift_eq_zero_of_bot (by linarith [h.height_le]) ha
  have hval : scalarEquiv (fibreChart E A x 0) = A x := by
    obtain ⟨a, ha, hAa⟩ : ∃ a, E a 0 = a ∧ A x = a := by
      rcases lt_abs.1 hR with h1 | h1
      · obtain ⟨a, ha, hA⟩ := h.static_top
        exact ⟨a, ha, hA x hx h1⟩
      · obtain ⟨a, ha, hA⟩ := h.static_bot
        exact ⟨a, ha, hA x hx (by linarith)⟩
    rw [scalarEquiv_fibreChart, hAa]
    simp [ha]
  have hcont : Tendsto
      (fun z : (P × B) × (Fin 1 → ℂ) => c.symm (scalarEquiv (fibreChart E A x z.2)))
      (𝓝 (q, 0)) (𝓝 (c.symm (A x))) := by
    rw [← hval]
    exact ((c.continuousAt_symm hmem).tendsto.comp ((scalarEquiv.continuous.tendsto _).comp
      (differentiableAt_of_isInvertible_fderiv hinv).continuousAt.tendsto)).comp
        (continuous_snd.tendsto _)
  filter_upwards [hcont.eventually hdrift, (h.isOpen_param.2.1.preimage
    (continuous_snd.comp continuous_fst)).mem_nhds (show (q, (0 : Fin 1 → ℂ)) ∈ _ from hq)]
    with z hz hzU
  have hd : H.twist.driftCoeff c (Complex.equivRealProdCLM.symm x,
      scalarEquiv (fibreChart E A x z.2)) = 0 := by
    show (_ : ℂ →L[ℝ] ℂ).comp (H.twist.drift _ _) = 0
    rw [hz]
    exact ContinuousLinearMap.comp_zero _
  have hF : F z.1.2 (Complex.equivRealProdCLM.symm x) = Complex.equivRealProdCLM.symm x :=
    (h.model_id x hx hR _ hzU).self_of_nhds
  have halong : driftAlong H.twist c F x (z.1.2, fibreChart E A x z.2) = 0 := by
    show scalarEquiv.symm.toContinuousLinearMap.comp ((H.twist.driftCoeff c
      (F z.1.2 (Complex.equivRealProdCLM.symm x), scalarEquiv (fibreChart E A x z.2))).comp _) = 0
    rw [hF, hd, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  simp [equationTerm, twistedTerm, halong]

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)

include hv

omit [BorderedRiemannSurface X] hv in
/-- Where the cut-off is one at an end the term of order zero turns small vectors by `-π / 2`, the
speed of the frame. -/
theorem zero_end_of_cutoff_one (j : Fin M.cover.size) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h1 : M.cutoff j (s, ε * (M.height + 1)) = 1)
    {q : P × M.data.Parameter} (hq : q ∈ M.domain) :
    ∀ᶠ z in 𝓝 (q, (0 : Fin 1 → ℂ)),
      M.zero j (s, ε * (M.height + 1)) z = -(Real.pi / 2) • Complex.I • z.2 := by
  set x : ℝ × ℝ := (s, ε * (M.height + 1)) with hx
  have hxs : x ∈ strip := ⟨hs, trivial⟩
  have hi : Disjoint (M.cover.nbhd j) E := by
    by_contra hi
    exact one_ne_zero (h1.symm.trans
      ((M.east_data j hi).cutoff_bounded x (le_abs_mul_add_one hε _)))
  have hd := M.twist_data j hi
  have hxW : x ∈ strip ∩ chartPart (M.cover.chart j) :=
    ⟨hxs, hd.cutoff.2.2 ⟨subset_tsupport _ (by rw [Function.mem_support, h1]; simp), hxs⟩⟩
  have hR : M.height < |x.2| := by
    have h := le_abs_self (M.height + 1)
    rw [hx, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul]
    linarith
  filter_upwards [hd.eventually_equationTerm_eq_zero hxW hR hq.2,
    (isOpen_ball.preimage continuous_snd).mem_nhds
      (show (q, (0 : Fin 1 → ℂ)) ∈ _ from mem_ball_self M.radius_pos)] with z hz hzb
  refine Eq.trans ?_ (M.toCurveModel.zero_end_of_cutoff_one j hε hs h1 hzb)
  show M.zero j x z = M.toCurveModel.zero j x z
  have hold := hd.toFlatChartData.pullZero_eq_of_static hxW hR (z := z) (z' := z)
    (equationLead (M.cover.readingChart j) J (chartModel M.data M.disc M.scale j))
    (Strips.equationLead (M.cover.readingChart j) J (chartModel M.data M.disc M.scale j)) hzb rfl
  have hterm : pullTerm (fibreChart (M.expMap j) (M.map j))
      (equationTerm (M.cover.readingChart j) J (chartModel M.data M.disc M.scale j)) x z = 0 := by
    rw [pullTerm]
    exact (congrArg _ hz).trans (map_zero _)
  simp only [zero, Strips.CurveModel.zero, if_pos hi, chartZero, Strips.chartZero, extendZero]
  refine congrArg (· + _) (congrArg (M.cutoff j x • ·) ?_)
  show pullZero _ _ _ x z + pullTerm _ _ x z = _
  exact (congrArg₂ (· + ·) hold hterm).trans (add_zero _)

/-- **The term of order zero at an end** is, on small vectors, the multiplication by `φ i` with `φ`
outside `π ℤ`. -/
theorem exists_zero_angle (j : Fin M.cover.size) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ M.domain,
      ∀ᶠ z in 𝓝 (q, (0 : Fin 1 → ℂ)),
        M.zero j (s, ε * (M.height + 1)) z = φ • Complex.I • z.2 := by
  have hhalf : ∀ (n : ℤ) (e : ℝ), e = 1 ∨ e = -1 → e * (Real.pi / 2) ≠ n * Real.pi := by
    intro n e he h
    have h2 : e = ((2 * n : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero)
        (h.trans (by ring))
    rcases he with rfl | rfl
    · have : (2 * n : ℤ) = 1 := by exact_mod_cast h2.symm
      omega
    · have : (2 * n : ℤ) = -1 := by exact_mod_cast h2.symm
      omega
  rcases M.cutoff_end hv j hε with h1 | h0
  · exact ⟨-(Real.pi / 2), fun n => by simpa using hhalf n (-1) (.inr rfl),
      fun s hs q hq => M.zero_end_of_cutoff_one j hε hs (h1 s hs) hq⟩
  · refine ⟨Real.pi / 2, fun n => by simpa using hhalf n 1 (.inl rfl),
      fun s hs q _ => Eventually.of_forall fun z => ?_⟩
    by_cases hi : Disjoint (M.cover.nbhd j) E <;>
      simp [zero, hi, chartZero, eastZero, extendZero, h0 s hs]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The linearised coefficients.**  Along a smooth decaying field of small values, with the term
of order zero taken at a section whose derivative in `t` decays, they are coefficients of a model
operator. -/
theorem isModelCoeff_lead_zero (hp : 2 < p) (hp' : p ≠ ⊤) (j : Fin M.cover.size)
    {f : ℝ × ℝ → Fin 1 → ℂ} (hf : IsSmoothDecaying f) (hfb : ∀ x ∈ strip, ‖f x‖ < M.radius)
    {z : (P × M.data.Parameter) × TR.StripSections 1 p}
    (hz : z ∈ TR.stripDomain M.domain M.radius) {ζ : ℝ × ℝ → Fin 1 → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε) :
    IsModelCoeff (fun x => M.lead j x (M.base, f x))
      (TR.linZero (M.lead j) (M.zero j) z ζ) := by
  have h := M.isSmoothStripCoeff j
  obtain ⟨-, hAc, -, hlim⟩ := h.linCoeff_props hp hp' hz hζc hζ0
  have hfB : MapsTo f strip (ball 0 M.radius) := fun x hx => mem_ball_zero_iff.2 (hfb x hx)
  have hsel : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => (q.1, (M.base, q.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.lead j q.1 (M.base, q.2))
      (strip ×ˢ ball 0 M.radius) :=
    h.contDiffOn_lead.comp hsel.contDiffOn fun q hq => ⟨hq.1, M.isOpen_domain.2, hq.2⟩
  have hJ : ContDiffOn ℝ ∞ (fun x => M.lead j x (M.base, f x)) strip :=
    ha.comp (contDiffOn_id.prodMk hf.smooth) fun x hx => ⟨hx, hfB hx⟩
  have hz1 : z.1 ∈ M.domain := hz.1
  have hend : ∀ (ε : ℝ) (L : Filter ℝ) (U : Set ℝ), (ε = 1 ∨ ε = -1) → IsOpen U → U ∈ L →
      Tendsto (fun t : ℝ => |t|) L atTop → (∀ T, ∀ᶠ t in L, T ≤ ε * t) →
      (∀ t ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : Fin 1 → ℂ) M.radius,
        M.lead j (s, t) (M.base, w) = M.lead j (s, ε * (M.height + 1)) (M.base, w)) →
      ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧
        (∃ l, TendsToStatic (fun x => M.lead j x (M.base, f x)) l L) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (TR.linZero (M.lead j) (M.zero j) z ζ)
          (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 (φ • Gauge.mulI 1)) := by
    intro ε L U hε hU hUL hL hLe hst
    obtain ⟨φ, hφ, hzero⟩ := M.exists_zero_angle hv j hε
    refine ⟨φ, hφ, ⟨_, TendsToStatic.comp (a := fun x w => M.lead j x (M.base, w)) isOpen_ball
      (mem_ball_self M.radius_pos) ha hf.smooth hfB hU hUL
      (fun s hs t ht w hw => hst t ht s hs w hw) (fun s _ => (hf.tendsto hL s).1)
      fun s _ => (hf.tendsto hL s).2⟩, fun s _ => ?_⟩
    have hder : ∀ r ∈ Icc (0 : ℝ) 1, (fderiv ℝ (M.zero j (r, ε * (M.height + 1))) (z.1, 0)).comp
        (ContinuousLinearMap.inr ℝ _ (Fin 1 → ℂ)) = φ • Gauge.mulI 1 := fun r hr => by
      have he : M.zero j (r, ε * (M.height + 1)) =ᶠ[𝓝 (z.1, 0)]
          ⇑((φ • Gauge.mulI 1).comp
            (ContinuousLinearMap.snd ℝ (P × M.data.Parameter) (Fin 1 → ℂ))) :=
        (hzero r hr z.1 hz1).mono fun w hw => by simp [hw]
      rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
      ext w
      simp
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨T, hT⟩ := hlim ε (ε * (M.height + 1))
      (hε.imp (fun h => ⟨h, by simp [h]⟩) fun h => ⟨h, by simp [h]⟩) (δ / 2) (half_pos hδ)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)) (hLe T)]
      with x hx
    rw [dist_eq_norm, ← hder x.1 hx.1]
    exact (hT x ⟨hx.1, trivial⟩ hx.2).2.trans_lt (half_lt_self hδ)
  refine ⟨hJ, hAc, fun x hx => (M.lead_base j hx (hfB hx)).1,
    fun x hx => (M.lead_base j hx (hfB hx)).2, ?_, ?_⟩
  · refine hend 1 atTop (Ioi (M.height + 1)) (.inl rfl) isOpen_Ioi (Ioi_mem_atTop _)
      tendsto_abs_atTop_atTop (fun T => (eventually_ge_atTop T).mono fun t ht => by simpa)
      fun t ht s hs w hw => ?_
    rw [one_mul]
    exact (h.static_pos s hs t (mem_Ioi.1 ht).le (M.base, w) ⟨M.isOpen_domain.2, hw⟩).1
  · refine hend (-1) atBot (Iio (-(M.height + 1))) (.inr rfl) isOpen_Iio (Iio_mem_atBot _)
      tendsto_abs_atBot_atTop
      (fun T => (eventually_le_atBot (-T)).mono fun t ht => by linarith)
      fun t ht s hs w hw => ?_
    rw [neg_one_mul]
    exact (h.static_neg s hs t (mem_Iio.1 ht).le (M.base, w) ⟨M.isOpen_domain.2, hw⟩).1

end CurveModel

end BorderedFloer.Isotopy
