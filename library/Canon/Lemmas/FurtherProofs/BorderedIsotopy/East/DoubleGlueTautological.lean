/-
The tautological maps of the curves glued from two merging sheets of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueTautological
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueFacts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy

/-!
# The tautological maps at two merging sheets of a twisted curve

On the old source the tautological map of a glued curve is that of a map which, about each fibre, is
continuous in the numbers, the parameter and the family, up to no merging.  Hence the tautological
map is continuous on the matched zeros of the twisted equation and the points without merging, and
glued curves near a twisted curve have its domain.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.exists_continuousOn_tautological`: the continuous map.
* `BorderedFloer.Isotopy.East.DoublePair.eventually_isDomain`: the domain.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

open private tendsto_mixedCurve_outer tendsto_mixedCurve_sheet exists_surface_of_adapted coordOf_eq
  from Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueTautological

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- What holds near no merging and the reference: an adapted structure, small readings, small
values in the discs and on the piece, and continuity of the map of the model. -/
private structure IsGood (δ : ℝ)
    (a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop where
  adapted : let w := M.data.deform a.2.1.2
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp
  params : a.2.1.2 ∈ M.params
  readings : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p a.2.2 i) x‖ ≤ δ
  disc : (|a.1.1| < D.gluingRadius / 8 ∧ |a.1.2| < D.gluingRadius / 8) ∧
    ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue a.1 a.2.2 k w‖ < M.size * Real.exp M.radius
  piece : D.IsMatchedZero hv hbd a.1 a.2 → ∀ z ∈ D.piece a.1,
    ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius
  curve : ∀ r, ContinuousAt (fun q : (Fin M.cover.size → TR.StripSections 1 p) × X =>
    M.curve q.1 q.2) (a.2.2, r)

variable {hv hbd} {δ : ℝ}
  {a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}

/-- In the zero set the map on the old source is continuous off the small coordinates. -/
private theorem IsGood.continuousAt_outerCurve (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : δ < M.radius)
    (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) {r : X}
    (hr : ∀ k, r ∈ D.disc k → |a.1.1| < ‖D.coordOf k r‖ / 8 ∧ |a.1.2| < ‖D.coordOf k r‖ / 8) :
    ContinuousAt (fun q : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × X =>
      D.outerCurve q.1.1 q.1.2 q.2) ((a.1, a.2.2), r) := by
  refine D.continuousAt_outerCurve hp hp' (h.curve r) fun k hk _ => ⟨(hr k hk).1, (hr k hk).2, ?_⟩
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  obtain ⟨hw, -⟩ := D.exists_sheet_eq k hk
  rcases ha with h0 | hz
  · obtain ⟨h1, -⟩ := hr k hk
    rw [h0] at h1 ⊢
    rw [D.discValue_zero k (fun e => by simp [e] at h1)]
    exact (D.discValue_zero_spec hv hbd hp' hδ h.readings k hw).1
  rcases le_or_gt D.gluingRadius ‖D.coordOf k r‖ with hle | hlt
  · exact h.disc.2 k _ hw hle
  · obtain ⟨h1, h2⟩ := hr k hk
    rw [abs_of_pos hz.small.1] at h1
    rw [abs_of_pos hz.small.2.1] at h2
    obtain ⟨hi, hne, hcov, -⟩ := sheetRoot_spec hz.small.1 hz.small.2.1 h1 h2 hw.2 k
    have := h.piece hz _ (show sheetRoot a.1.1 a.1.2 k (D.coordOf k r) ∈ D.piece a.1 from
      ⟨hi, hne, by rw [hcov]; linarith⟩)
    rw [D.innerValue_sheetRoot hz.small.1 hz.small.2.1 hz.matched k hw.2 h1 h2
      (by linarith)] at this
    exact this

/-- Glued curves at good matched zeros are continuous. -/
private theorem IsGood.continuous_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : D.IsGood hv hbd δ a) (hz : D.IsMatchedZero hv hbd a.1 a.2) {β : ℝ} {X' : Type}
    [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'}
    {j : ℂ → X'} (hG : D.IsGlued a.2.1.2 β a.1 f i j) :
    Continuous (D.gluedCurve a.1 a.2.2 i j) := by
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  have := ‹BorderedRiemannSurface X›.toT2Space
  refine hG.continuous_gluedCurve hz.matched
    (D.continuousOn_outerCurve hp hp' (by linarith [h.disc.1.1]) (by linarith [h.disc.1.2])
      (continuous_iff_continuousAt.2 fun r => ContinuousAt.comp' (f := fun r : X => (a.2.2, r))
        (h.curve r) (continuous_const.prodMk continuous_id).continuousAt) h.disc.2)
    (D.continuousOn_innerCurve (hz.differentiableOn_reading hp hp') (h.piece hz))

/-- A good point of the zero set has one tautological map. -/
private theorem IsGood.exists_isTautological (hp : 2 < p) (hp' : p ≠ ⊤)
    (hPm : Pm.ncard = H.genus) (hEb : E ⊆ (𝓡∂ 2).boundary X) (hR : D.radius ≤ 1 / 2)
    (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) :
    ∃ T, (a.1 = 0 → IsTautological H.1 Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) T) ∧
      (D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H.1 (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) T) := by
  by_cases hs : a.1 = 0
  · have hc : Continuous (M.curve a.2.2) := continuous_iff_continuousAt.2 fun r =>
      ContinuousAt.comp' (f := fun r : X => (a.2.2, r)) (h.curve r)
        (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨-, -, G, -, -, hG⟩ := M.data.exists_deformTuple (H := H.1) hPm h.adapted
    obtain ⟨T, hT, -⟩ := hG _ hc
    exact ⟨T, fun _ => hT, fun hz => absurd hz.small.1 (by simp [hs])⟩
  have hz : D.IsMatchedZero hv hbd a.1 a.2 := ha.resolve_left hs
  obtain ⟨hp0, hq0, h8p, h8q⟩ := hz.small
  obtain ⟨β₀, X₀, tX₀, cX₀, f₀, i₀, j₀, hG₀⟩ := D.exists_isGlued hEb h.params hR hp0 hq0 h8p h8q
    (exists_surface_of_adapted h.adapted)
  obtain ⟨T₀, hT₀⟩ := hG₀.exists_isTautological_gluedCurve hPm
    (IsGood.continuous_gluedCurve D hp hp' h hz hG₀)
  refine ⟨T₀, fun e => absurd e hs, fun _ β X' _ _ f i j hG => ?_⟩
  obtain ⟨T, hT⟩ := hG.exists_isTautological_gluedCurve hPm
    (IsGood.continuous_gluedCurve D hp hp' h hz hG)
  obtain ⟨c, hc, hcg⟩ := exists_between (max_lt h8p h8q)
  rw [max_lt_iff] at hc
  rw [(hG₀.isTautological_mixedCurve hz.matched 0 hc.1 hc.2 hcg hT₀).unique
    (hG.isTautological_mixedCurve hz.matched 0 hc.1 hc.2 hcg hT)]
  exact hT

/-- Over a point a threshold separates the small coordinates from the others, and some number is
a root of the quadratic of the small ones. -/
private theorem exists_threshold
    {a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) (ζ : ℂ) :
    ∃ c : ℝ, ∃ t : ℂ, max (8 * |a.1.1|) (8 * |a.1.2|) < c ∧ c < D.gluingRadius ∧
      ∀ k r, r ∈ D.disc k → completion (M.data.deform a.2.1.2) Pm Pp r = ζ →
        ‖D.coordOf k r‖ ≤ c → ‖D.coordOf k r‖ ≤ max (8 * |a.1.1|) (8 * |a.1.2|) ∧
          (a.1 ≠ 0 → t ^ 2 - (D.coordOf k r + ((a.1.1 - a.1.2 : ℝ) : ℂ)) * t -
            ((a.1.1 * a.1.2 : ℝ) : ℂ) = 0) := by
  obtain ⟨β, hβ⟩ := D.exists_shift hEb h.params
  set m := max (8 * |a.1.1|) (8 * |a.1.2|)
  have hm : m < D.gluingRadius := max_lt (by linarith [h.disc.1.1]) (by linarith [h.disc.1.2])
  obtain ⟨c, hmc, hcg, hc⟩ : ∃ c, m < c ∧ c < D.gluingRadius ∧ ∀ k r, r ∈ D.disc k →
      completion (M.data.deform a.2.1.2) Pm Pp r = ζ → ‖D.coordOf k r‖ ≤ c →
      ‖D.coordOf k r‖ ≤ m := by
    by_cases hex : ∃ k r, r ∈ D.disc k ∧ completion (M.data.deform a.2.1.2) Pm Pp r = ζ ∧
        m < ‖D.coordOf k r‖ ∧ ‖D.coordOf k r‖ < D.gluingRadius
    · obtain ⟨k₀, r₀, hr₀, he₀, hm₀, hg₀⟩ := hex
      obtain ⟨c, hc1, hc2⟩ := exists_between hm₀
      refine ⟨c, hc1, hc2.trans hg₀, fun k r hr he hle => ?_⟩
      rw [coordOf_eq D hβ hr (hle.trans_lt (hc2.trans hg₀)) he hr₀ hg₀ he₀] at hle
      linarith
    · obtain ⟨c, hc1, hc2⟩ := exists_between hm
      exact ⟨c, hc1, hc2, fun k r hr he hle => not_lt.1 fun hlt =>
        hex ⟨k, r, hr, he, hlt, hle.trans_lt hc2⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, a.1 ≠ 0 → ∀ k r, r ∈ D.disc k →
      completion (M.data.deform a.2.1.2) Pm Pp r = ζ → ‖D.coordOf k r‖ ≤ m →
      t ^ 2 - (D.coordOf k r + ((a.1.1 - a.1.2 : ℝ) : ℂ)) * t -
        ((a.1.1 * a.1.2 : ℝ) : ℂ) = 0 := by
    by_cases hex : a.1 ≠ 0 ∧ ∃ k r, r ∈ D.disc k ∧
        completion (M.data.deform a.2.1.2) Pm Pp r = ζ ∧ ‖D.coordOf k r‖ ≤ m
    swap
    · exact ⟨0, fun hne k r hr he hle => absurd ⟨hne, k, r, hr, he, hle⟩ hex⟩
    obtain ⟨hne, k₀, r₀, hr₀, he₀, hle₀⟩ := hex
    have hz := ha.resolve_left hne
    set w₀ := D.coordOf k₀ r₀
    obtain ⟨-, hy, hyw⟩ := (nearRoot_spec (t := 0) hz.small.1 hz.small.2.1
      (D.exists_sheet_eq k₀ hr₀).1.2).1 true
    refine ⟨nearRoot a.1.1 a.1.2 0 true w₀, fun _ k r hr he hle => ?_⟩
    rw [coordOf_eq D hβ hr (hle.trans_lt hm) he hr₀ (hle₀.trans_lt hm) he₀]
    set y := nearRoot a.1.1 a.1.2 0 true w₀
    show y ^ 2 - (w₀ + _) * y - _ = 0
    rw [show w₀ = doubleCover a.1.1 a.1.2 y from hyw.symm]
    simp only [doubleCover]
    field_simp
    push_cast
    ring
  exact ⟨c, t, hmc, hcg, fun k r hr he hle => ⟨hc k r hr he hle, fun hne =>
    ht hne k r hr he (hc k r hr he hle)⟩⟩

/-- Near no merging and the reference all is good. -/
private theorem eventually_isGood {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) {r c : ℝ} (hr : M.IsChangeRadius r) (hc : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∃ δ < M.radius, ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsGood hv hbd δ a := by
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  obtain ⟨δ, hδ, hδr⟩ := exists_between (max_lt hc hr.pos)
  have hne : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun q hq =>
    h.avoids q (hq ▸ ⟨1 / 2, by norm_num, rfl⟩)
  refine ⟨δ, hδr.trans_le hr.le_radius, ?_⟩
  have hs : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.1)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) := continuous_fst.tendsto _
  have hb : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto _
  have hη : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 η₀) := (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2),
      hη.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hδ
        fun i x => (hη₀ i x).trans (le_max_left c 0)),
      hs.norm.eventually (eventually_lt_nhds (show ‖(0 : ℝ × ℝ)‖ < D.gluingRadius / 8 by
        rw [norm_zero]; linarith)),
      (hs.prodMk_nhds hη).eventually
        (D.eventually_discValue hv hbd hp hp' hne hr hc hη₀ hu hg),
      D.eventually_innerValue hv hbd hp hp' hne hr hc hη₀ hu]
      with a h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, ⟨⟨(norm_fst_le a.1).trans_lt h4, (norm_snd_le a.1).trans_lt h4⟩,
    fun k w hw hle => (h5.2 k w hw hle).1⟩, fun hz z hzp => (h6 hz z hzp).1,
    fun q => M.continuousAt_curve hv hbd hp hp' hr hδr h3 q⟩

/-- A choice of tautological maps on good points of the zero set is continuous there. -/
private theorem continuousWithinAt_choice (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : δ < M.radius)
    (hPm : Pm.ncard = H.genus) (hEb : E ⊆ (𝓡∂ 2).boundary X) (hR : D.radius ≤ 1 / 2)
    {S : Set ((ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))}
    (hS : ∀ a ∈ S, D.IsGood hv hbd δ a ∧ a ∈ D.zeroSet hv hbd)
    {T : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : ∀ a ∈ S,
      (a.1 = 0 → IsTautological H.1 Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) (T a)) ∧
      (D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H.1 (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) (T a)))
    {a₁ : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (ha₁ : a₁ ∈ S) : ContinuousWithinAt T S a₁ := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  obtain ⟨hg, hg3, hrad⟩ := D.gluingRadius_spec
  refine M.data.continuousWithinAt_tautological (S := S) (β := fun a => a.2.1.2) ha₁ hv hPm
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun a ha => (hS a ha).1.adapted) fun ζ => ?_
  obtain ⟨c, t, hmc, hcg, hc⟩ := D.exists_threshold hEb (hS a₁ ha₁).1 (hS a₁ ha₁).2 (ζ : ℂ)
  refine ⟨fun a => D.mixedCurve t c a.1 a.2.2, ?_, fun r hrζ => ?_⟩
  · have hev : ∀ᶠ a in 𝓝 a₁, max (8 * |a.1.1|) (8 * |a.1.2|) < c :=
      (((continuous_const.mul (continuous_abs.comp (continuous_fst.comp continuous_fst))).max
        (continuous_const.mul (continuous_abs.comp (continuous_snd.comp continuous_fst)))).tendsto
          a₁).eventually (eventually_lt_nhds hmc)
    filter_upwards [nhdsWithin_le_nhds hev, eventually_mem_nhdsWithin] with a hac ha
    rcases (hS a ha).2 with h0 | hz
    · rw [h0, D.mixedCurve_zero]
      exact (hT a ha).1 h0
    · obtain ⟨hp0, hq0, h8p, h8q⟩ := hz.small
      obtain ⟨β', X', _, _, f, i, j, hG⟩ :=
        D.exists_isGlued hEb (hS a ha).1.params hR hp0 hq0 h8p h8q
        (exists_surface_of_adapted (hS a ha).1.adapted)
      rw [max_lt_iff, abs_of_pos hp0, abs_of_pos hq0] at hac
      exact hG.isTautological_mixedCurve hz.matched t hac.1 hac.2 hcg
        ((hT a ha).2 hz β' X' f i j hG)
  have hl : ∀ {f : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
      ℝ × ℝ}, Continuous f → Tendsto (fun q : ((ℝ × ℝ) × (P × M.data.Parameter) ×
        (Fin M.cover.size → TR.StripSections 1 p)) × X => f q.1) (𝓝[S] a₁ ×ˢ 𝓝 r) (𝓝 (f a₁)) :=
    fun hf => (hf.tendsto a₁).comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have hS₁ := hl continuous_fst
  have hF₁ : Tendsto (fun q : ((ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) × X => q.1.2.2) (𝓝[S] a₁ ×ˢ 𝓝 r)
      (𝓝 a₁.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto a₁).comp
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
  by_cases hin : ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ ≤ c
  · obtain ⟨k, hk, hle⟩ := hin
    have hlem := (hc k r hk hrζ hle).1
    refine tendsto_mixedCurve_sheet D hv hbd hp hp' (δ := δ) hS₁ hF₁ tendsto_snd hk
      (hlem.trans_lt hmc) hcg ?_ ((hS a₁ ha₁).1.curve r) (fun e => ?_) fun hne => ?_
    · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with q hq hne
      have hz := (hS _ hq).2.resolve_left hne
      exact ⟨hz.small.1, hz.small.2.1, (hS _ hq).1.readings, hz.differentiableOn_reading hp hp',
        hz.matched⟩
    · have hm0 : max (8 * |a₁.1.1|) (8 * |a₁.1.2|) = 0 := by simp [e]
      exact norm_le_zero_iff.1 (hm0 ▸ hlem)
    · have hz := (hS a₁ ha₁).2.resolve_left hne
      exact ⟨hz.small.1, hz.small.2.1, hz.differentiableOn_reading hp hp', (hS a₁ ha₁).1.piece hz,
        (hc k r hk hrζ hle).2 hne⟩
  · push Not at hin
    refine tendsto_mixedCurve_outer D hS₁ hF₁ tendsto_snd (by linarith) hin
      (IsGood.continuousAt_outerCurve D hp hp' hδ (hS a₁ ha₁).1 (hS a₁ ha₁).2 fun k hk => ?_)
    have := hin k hk
    constructor <;> linarith [le_max_left (8 * |a₁.1.1|) (8 * |a₁.1.2|),
      le_max_right (8 * |a₁.1.1|) (8 * |a₁.1.2|)]

variable (hv hbd) in
/-- **The tautological map is continuous**: near no merging and a small family whose map is that
of the curve there is one continuous map on the matched zeros and the points without merging,
tautological for the map of the model without merging and for every glued curve at a matched
zero. -/
theorem exists_continuousOn_tautological {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : D.radius ≤ 1 / 2) (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∃ W ∈ 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      ∃ T : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
        ContinuousOn T (W ∩ D.zeroSet hv hbd) ∧
        (∀ a ∈ W, a.1 = 0 →
          IsTautological H.1 Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) (T a)) ∧
        ∀ a ∈ W, D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
          [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
          D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H.1 (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f)
            (T a) := by
  have hPm : Pm.ncard = H.genus := by
    rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => h.punctures.2.1 (.inr hq)
  obtain ⟨δ', hδ', hW⟩ := D.eventually_isGood (hv := hv) (hbd := hbd) hp hp' h hδ hc hη₀ hu
  have hex : ∀ a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p),
      D.IsGood hv hbd δ' a ∧ a ∈ D.zeroSet hv hbd → _ := fun a ha =>
    IsGood.exists_isTautological D hp hp' hPm hEb hR ha.1 ha.2
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
    ⟨(hex _ ⟨hW.self_of_nhds, .inl rfl⟩).choose⟩
  choose! T hT using hex
  exact ⟨{a | D.IsGood hv hbd δ' a}, hW, T,
    fun a₁ ha₁ => D.continuousWithinAt_choice hp hp' hδ' hPm hEb hR (fun a ha => ha)
      (fun a ha => hT a ha) ha₁,
    fun a ha h0 => (hT a ⟨ha, .inl h0⟩).1 h0, fun a ha hz => (hT a ⟨ha, .inr hz⟩).2 hz⟩

variable (hv hbd) in
/-- **Glued curves near a curve have its domain.** -/
theorem eventually_isDomain {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : D.radius ≤ 1 / 2) (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hn : H.IsDomain Pm Pp u v n) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j → ∀ (J' : H.StructureFamily) (x' y' : H.Generator)
          (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (E' : Set X'),
          IsSimpleCurve H J' x' y' ρs' (i '' Pm) (i '' Pp) E' (D.gluedCurve a.1 a.2.2 i j)
            (gluedProj f) →
          H.IsDomain (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) n := by
  obtain ⟨W, hW, T, hT, h0, hz⟩ :=
    D.exists_continuousOn_tautological hv hbd hp hp' hR h hδ hc hη₀ hu
  set a₀ : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) :=
    ((0 : ℝ × ℝ), (M.base, η₀))
  have ha₀ : a₀ ∈ W ∩ D.zeroSet hv hbd := ⟨mem_of_mem_nhds hW, .inl rfl⟩
  have hw : IsTautological H.1 Pm Pp u v (T a₀) := by
    have := h0 a₀ ha₀.1 rfl
    simpa [a₀, CurveModel.base, hu] using this
  filter_upwards [eventually_nhdsWithin_iff.1
    ((hT a₀ ha₀).eventually (h.eventually_isDomain hw hn)), hW]
    with a ha haW hza β X' _ _ f i j hG J' x' y' ρs' E' hc'
  exact ha ⟨haW, .inr hza⟩ X' H.twist H.connected_support H.free_below J' x' y' ρs' _ _ E' _ _ hc'
    (hz a haW hza β X' f i j hG)

end BorderedFloer.Isotopy.East.DoublePair

end
