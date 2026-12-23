/-
Sections of two levels near a broken twisted curve as matched pairs of increments.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenMatched
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenSectionsMatch
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelFamily

/-!
# Sections near a broken twisted curve as matched pairs

As for curves, the weighted glued equations vanish at the sections of the two levels of late curves
near a broken curve.  So these are, minus the sections of the levels, matched pairs of small
increments: gluing finds the curves.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eventually_mul_valueEnd_top`,
  `BorderedFloer.Isotopy.CurveModel.eventually_mul_valueEnd_bot`: the weighted equations.
* `BorderedFloer.Isotopy.eventually_isMatchedPair`: **matched pairs**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace CurveModel

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set H.Surface}
  {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ) {γ : Type*} [Fintype γ]
  (ch : γ ↪ Fin M.cover.size) (hv : IsStripMap v Pm Pp)
  {b : ℕ → M.data.Parameter} (hb : Tendsto b atTop (𝓝 0)) {h : ℕ → ℝ}

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hc : IsSimpleCurve H J x y ρs Pm Pp E u v} {δ : ℝ} {c s : ℕ → ℝ} {I : ℕ → Set ℝ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {ξ : (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}
  {η : ℕ → (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}
  {G : ℕ → Set X}
  (hab : ∀ i, TR.IsSmoothStripCoeff M.params M.radius (M.height + 1)
    (M.pathLead J i) (M.pathZero J i))
  {c₀ : ℝ} (hc₀ : c₀ < M.radius)
  (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hc.isStripMap
    (M.isFrame hc.boundary hc.isStripMap)) p ξ.1 i) a‖ ≤ c₀)
  (hs : Tendsto s atTop atTop)

include hab hc₀ hξ hb in
/-- **The values of the strips on a part**: eventually the equations of the strips at the
readings vanish over the parts where the cut-offs do not. -/
theorem eventually_stripMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : M.IsPartSections hc δ b c G I w ξ η) :
    ∀ᶠ n in atTop, ∀ i, ∀ᵐ a ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      toC a ∈ (M.cover.chart i).target → M.cover.psi i (chartPoint (M.cover.chart i) a) ≠ 0 →
      chartPoint (M.cover.chart i) a ∈ G n →
      TR.stripMap (M.pathLead J i) (M.pathZero J i) (readAt (M.cover.reading hc.isStripMap
        (M.isFrame hc.boundary hc.isStripMap)) i (b n, (η n).1)) a = 0 := by
  filter_upwards [hsec.equation, hsec.readings _ (half_pos (sub_pos.2 hc₀)),
    hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2)] with n heq hread hbn i
  have hdiff : ∀ a, ‖CR.rep (combine (M.cover.reading hc.isStripMap
      (M.isFrame hc.boundary hc.isStripMap)) p ((η n).1 - ξ.1) i) a‖ ≤ (M.radius - c₀) / 2 :=
    fun a => by
      by_cases ha : a ∈ strip
      · exact hread i a ha
      · rw [CR.rep_of_notMem _ ha, norm_zero]
        linarith
  have hdom : readAt (M.cover.reading hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)) i
      (b n, (η n).1) ∈ TR.stripDomain M.params M.radius := by
    refine ⟨hbn, (M.radius - c₀) / 2 + c₀, by linarith, fun a => ?_⟩
    have h := Gluing.norm_rep_add_le hp hp' hdiff (hξ i) a
    rwa [← Pi.add_apply, ← map_add, sub_add_cancel] at h
  filter_upwards [(hab i).stripMap_ae hp hp' hdom, heq i] with a ha he h1 h2 h3
  rw [ha, readAt_apply]
  exact he h1 h2 h3

include hab hc₀ hξ hb hs in
/-- **The weighted equation of a lower level** vanishes for long necks. -/
theorem eventually_mul_valueEnd_top (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : M.IsPartSections hc δ b c
      (fun n => (M.data.upperPart (b n) Pm Pp (5 / 4 * s n))ᶜ) I w ξ η)
    (hch : ∀ q ∈ Pp, ∃ m, q ∈ M.cover.nbhd (ch m))
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') {r₀ : ℝ}
    (hS' : Gluing.IsIsolatedCharts (M.cover.system hc.isStripMap hL').glue ch (Ici r₀)) :
    ∀ᶠ n in atTop, ∀ hR : 2 * r₀ ≤ s n,
      ∀ v₀ : (M.cover.system hc.isStripMap hL').values p,
        (v₀ : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
          gluedMap (M.cover.reading hc.isStripMap (M.isFrame hc.boundary hc.isStripMap))
            (M.cover.gluing hc.isStripMap hL') (M.pathLead J) (M.pathZero J) (b n, (η n).1) →
        (Gluing.isNeck_neckValueMul.leftEnd (Gluing.valueEnd hp' hS'.1) hR).mul
          (Gluing.neckWeight (s n)) v₀ = 0 := by
  filter_upwards [M.eventually_stripMap_eq_zero hb hab hc₀ hξ hp hp' hsec,
    M.eventually_chart_of_high ch hc.isStripMap hb
      (hs.const_mul_atTop (show (0 : ℝ) < 5 / 4 by norm_num)) hch,
    hs.eventually (eventually_gt_atTop 0)] with n hzero hhigh hpos hR v₀ hv₀
  have hval := fun i => M.cover.ae_combineValue_gluing_eq_zero hc.isStripMap hL' hp'
    (G := (M.data.upperPart (b n) Pm Pp (5 / 4 * s n))ᶜ) hzero i
  have hkey : ∀ i a, toC a ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) a) ≠ 0 →
      chartPoint (M.cover.chart i) a ∈ M.data.upperPart (b n) Pm Pp (5 / 4 * s n) →
      i ∈ range ch ∧ 5 / 4 * s n ≤ a.2 := by
    intro i a hat hψ hup
    have hq := (M.cover.chart i).map_target' hat
    rw [M.cover.source_eq] at hq
    obtain ⟨-, hle⟩ := hup.resolve_left fun e => hq.2 (.inr e)
    obtain ⟨m, him, hone⟩ := hhigh _ hq.2 hle
    obtain rfl := hone i hψ
    refine ⟨mem_range_self m, hle.trans_eq (him.symm.trans ?_)⟩
    rw [show (M.cover.chart (ch m)).toFun ((M.cover.chart (ch m)).invFun (toC a)) = toC a
      from (M.cover.chart (ch m)).right_inv' hat]
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [Gluing.IsNeck.leftEnd, Gluing.End.mul_moved]
  refine Gluing.mul_valueEnd_eq_zero hp' hS' ?_ (fun i hi => ?_) fun m => ?_
  · rw [← map_one (Gluing.timeTranslate (-s n)), ← map_sub]
    exact Gluing.timeTranslate_mem_Ici hR _ (Gluing.isSplit_neck hpos).compl_mem
  · refine Lp.ext ?_
    filter_upwards [hval i, Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)] with a ha h0
    rw [h0, hv₀]
    exact ha fun h1 h2 => by
      by_contra h3
      exact hi (hkey i a h1 h2 (not_not.1 h3)).1
  · filter_upwards [hval (ch m)] with a ha hne
    rw [hv₀]
    refine ha fun h1 h2 h3 => hne ?_
    have hle := (hkey (ch m) a h1 h2 h3).2
    rw [Gluing.coe_timeTranslate, ← sub_eq_add_neg, Gluing.neckWeight_eq_zero hpos (by linarith)]

include hab hc₀ hξ hb hs in
/-- **The weighted equation of an upper level** vanishes for long necks. -/
theorem eventually_mul_valueEnd_bot (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : M.IsPartSections hc δ b c
      (fun n => (M.data.lowerPart (b n) Pm Pp (-(5 / 4 * s n)))ᶜ) I w ξ η)
    (hch : ∀ q ∈ Pm, ∃ m, q ∈ M.cover.nbhd (ch m))
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') {r₀ : ℝ}
    (hT' : Gluing.IsIsolatedCharts (M.cover.system hc.isStripMap hL').glue ch (Iic (-r₀))) :
    ∀ᶠ n in atTop, ∀ hR : 2 * r₀ ≤ s n,
      ∀ v₀ : (M.cover.system hc.isStripMap hL').values p,
        (v₀ : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
          gluedMap (M.cover.reading hc.isStripMap (M.isFrame hc.boundary hc.isStripMap))
            (M.cover.gluing hc.isStripMap hL') (M.pathLead J) (M.pathZero J) (b n, (η n).1) →
        (Gluing.isNeck_neckValueMul.rightEnd (Gluing.valueEnd hp' hT'.1) hR).mul
          (1 - Gluing.neckWeight (s n)) v₀ = 0 := by
  filter_upwards [M.eventually_stripMap_eq_zero hb hab hc₀ hξ hp hp' hsec,
    M.eventually_chart_of_low ch hc.isStripMap hb (tendsto_neg_atTop_atBot.comp
      (hs.const_mul_atTop (show (0 : ℝ) < 5 / 4 by norm_num))) hch,
    hs.eventually (eventually_gt_atTop 0)] with n hzero hlow hpos hR v₀ hv₀
  have hval := fun i => M.cover.ae_combineValue_gluing_eq_zero hc.isStripMap hL' hp'
    (G := (M.data.lowerPart (b n) Pm Pp (-(5 / 4 * s n)))ᶜ) hzero i
  have hkey : ∀ i a, toC a ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) a) ≠ 0 →
      chartPoint (M.cover.chart i) a ∈ M.data.lowerPart (b n) Pm Pp (-(5 / 4 * s n)) →
      i ∈ range ch ∧ a.2 ≤ -(5 / 4 * s n) := by
    intro i a hat hψ hlo
    have hq := (M.cover.chart i).map_target' hat
    rw [M.cover.source_eq] at hq
    obtain ⟨-, hle⟩ := hlo.resolve_left fun e => hq.2 (.inl e)
    obtain ⟨m, him, hone⟩ := hlow _ hq.2 hle
    obtain rfl := hone i hψ
    refine ⟨mem_range_self m, le_of_eq_of_le (Eq.trans ?_ him) hle⟩
    rw [show (M.cover.chart (ch m)).toFun ((M.cover.chart (ch m)).invFun (toC a)) = toC a
      from (M.cover.chart (ch m)).right_inv' hat]
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [Gluing.IsNeck.rightEnd, Gluing.End.mul_moved]
  refine Gluing.mul_valueEnd_eq_zero hp' hT' ?_ (fun i hi => ?_) fun m => ?_
  · rw [← map_one (Gluing.timeTranslate (-(-s n))), ← map_sub, map_one, sub_sub_cancel]
    exact Gluing.timeTranslate_mem_Iic hR _ (Gluing.isSplit_neck hpos).mem
  · refine Lp.ext ?_
    filter_upwards [hval i, Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)] with a ha h0
    rw [h0, hv₀]
    exact ha fun h1 h2 => by
      by_contra h3
      exact hi (hkey i a h1 h2 (not_not.1 h3)).1
  · filter_upwards [hval (ch m)] with a ha hne
    rw [hv₀]
    refine ha fun h1 h2 h3 => hne ?_
    have hle := (hkey (ch m) a h1 h2 h3).2
    rw [Gluing.coe_timeTranslate, neg_neg, Gluing.coe_one_sub,
      Gluing.neckWeight_eq_one hpos (by linarith), sub_self]

end CurveModel

section Pair

variable {S : TwoStories Z} {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {V : Set S.Surface} {Jp₁ : P₁ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface}
  {Jp₂ : P₂ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface} {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂]
  {J : S.StructureFamily} {x z y : S.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Gluing in
set_option maxSynthPendingDepth 3 in
/-- **Matched pairs.**  For long necks sections of two levels that solve their equations below
and above five quarters of half the neck and agree around its middle are, minus the sections of
the levels, small increments, matched once they keep the normalisations. -/
theorem eventually_isMatchedPair {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {γ : Type*} [Fintype γ]
    (M₁ : CurveModel S.first V Jp₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel S.second V Jp₂ U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    {h₁ : IsSimpleCurve S.first J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁}
    {h₂ : IsSimpleCurve S.second J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂}
    {δ₁ δ₂ : ℝ} {b₁ : ℕ → M₁.data.Parameter} {b₂ : ℕ → M₂.data.Parameter} {c₁ c₂ s : ℕ → ℝ}
    {I₁ I₂ : ℕ → Set ℝ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
    {ξ₁ : (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {η₁ : ℕ → (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {ξ₂ : (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    {η₂ : ℕ → (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    (hsec₁ : M₁.IsPartSections h₁ δ₁ b₁ c₁
      (fun n => (M₁.data.upperPart (b₁ n) Pm₁ Pp₁ (5 / 4 * s n))ᶜ) I₁ w ξ₁ η₁)
    (hsec₂ : M₂.IsPartSections h₂ δ₂ b₂ c₂
      (fun n => (M₂.data.lowerPart (b₂ n) Pm₂ Pp₂ (-(5 / 4 * s n)))ᶜ) I₂ w ξ₂ η₂)
    (hb₁ : Tendsto b₁ atTop (𝓝 0)) (hb₂ : Tendsto b₂ atTop (𝓝 0))
    (hs : Tendsto s atTop atTop)
    (hab₁ : ∀ i, TR.IsSmoothStripCoeff M₁.params M₁.radius (M₁.height + 1)
      (M₁.pathLead J i) (M₁.pathZero J i))
    (hab₂ : ∀ i, TR.IsSmoothStripCoeff M₂.params M₂.radius (M₂.height + 1)
      (M₂.pathLead J i) (M₂.pathZero J i))
    {a₁ a₂ : ℝ} (ha₁ : a₁ < M₁.radius) (ha₂ : a₂ < M₂.radius)
    (hξ₁ : ∀ i a, ‖CR.rep (combine (M₁.cover.reading h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)) p ξ₁.1 i) a‖ ≤ a₁)
    (hξ₂ : ∀ i a, ‖CR.rep (combine (M₂.cover.reading h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)) p ξ₂.1 i) a‖ ≤ a₂)
    (ch : γ ↪ Fin M₁.cover.size) (ch' : γ ↪ Fin M₂.cover.size)
    (hch : ∀ q ∈ Pp₁, ∃ m, q ∈ M₁.cover.nbhd (ch m))
    (hch' : ∀ q ∈ Pm₂, ∃ m, q ∈ M₂.cover.nbhd (ch' m))
    (hmatch : ∀ m, ∀ᶠ n in atTop, ∀ a ∈ strip, |a.2| < s n / 8 →
      CR.rep ((η₁ n).1 (ch m)) (GLUA.timeShift (s n) a) =
        CR.rep ((η₂ n).1 (ch' m)) (GLUA.timeShift (-s n) a))
    (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K)
    {L₁ : Fin M₁.cover.size → Fin M₁.cover.size → X₁ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {L₂ : Fin M₂.cover.size → Fin M₂.cover.size → X₂ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL₁ : M₁.cover.IsFrame L₁) (hL₂ : M₂.cover.IsFrame L₂) {r₀ : ℝ}
    (hS : IsIsolatedCharts (M₁.cover.system h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)).glue ch (Ici r₀))
    (hS' : IsIsolatedCharts (M₁.cover.system h₁.isStripMap hL₁).glue ch (Ici r₀))
    (hT : IsIsolatedCharts (M₂.cover.system h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)).glue ch' (Iic (-r₀)))
    (hT' : IsIsolatedCharts (M₂.cover.system h₂.isStripMap hL₂).glue ch' (Iic (-r₀)))
    {N : M₁.data.Parameter × (M₁.cover.system h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p →
      (M₁.cover.system h₁.isStripMap hL₁).values p}
    (hN : ∀ a, (N a : Fin M₁.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap (M₁.cover.reading h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap))
        (M₁.cover.gluing h₁.isStripMap hL₁) (M₁.pathLead J) (M₁.pathZero J)
        (((0 : M₁.data.Parameter), ξ₁.1) + (a.1, a.2.1)))
    {N' : M₂.data.Parameter × (M₂.cover.system h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p →
      (M₂.cover.system h₂.isStripMap hL₂).values p}
    (hN' : ∀ a, (N' a : Fin M₂.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap (M₂.cover.reading h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap))
        (M₂.cover.gluing h₂.isStripMap hL₂) (M₂.pathLead J) (M₂.pathZero J)
        (((0 : M₂.data.Parameter), ξ₂.1) + (a.1, a.2.1)))
    (l : M₁.data.Parameter × (M₁.cover.system h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p →L[ℝ] F)
    (l' : M₂.data.Parameter × (M₂.cover.system h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p →L[ℝ] F') :
    ∀ m > 0, ∀ᶠ n in atTop,
      IsSmallIncrement ch (M₁.cover.reading h₁.isStripMap
        (M₁.isFrame h₁.boundary h₁.isStripMap)) m (b₁ n, η₁ n - ξ₁) ∧
      IsSmallIncrement ch' (M₂.cover.reading h₂.isStripMap
        (M₂.isFrame h₂.boundary h₂.isStripMap)) m (b₂ n, η₂ n - ξ₂) ∧
      ∀ hR : 2 * r₀ ≤ s n, l (b₁ n, η₁ n - ξ₁) = 0 → l' (b₂ n, η₂ n - ξ₂) = 0 →
        IsMatchedPair (neckWeight (s n))
          ((isNeck_neckMul hW).leftEnd
            ((sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) hR)
          ((isNeck_neckMul hW).rightEnd
            ((sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) hR)
          (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hR)
          (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hR) N N' l l'
          (piIsometry γ (hW.shiftEquiv (s n)) fun k => ξ₁.1 (ch k))
          (piIsometry γ (hW.shiftEquiv (-s n)) fun k => ξ₂.1 (ch' k))
          ((b₁ n, η₁ n - ξ₁), (b₂ n, η₂ n - ξ₂)) := by
  intro m hm
  filter_upwards [hsec₁.readings m hm, hsec₂.readings m hm,
    hb₁.norm.eventually (eventually_le_nhds (by rw [norm_zero]; exact hm)),
    hb₂.norm.eventually (eventually_le_nhds (by rw [norm_zero]; exact hm)),
    M₁.eventually_mul_valueEnd_top ch hb₁ hab₁ ha₁ hξ₁ hs hp hp' hsec₁ hch hL₁ hS',
    M₂.eventually_mul_valueEnd_bot ch' hb₂ hab₂ ha₂ hξ₂ hs hp hp' hsec₂ hch' hL₂ hT',
    eventually_all.2 hmatch, hs.eventually (eventually_gt_atTop 0)]
    with n hr₁ hr₂ hb₁n hb₂n he₁ he₂ hov hpos
  refine ⟨M₁.isSmallIncrement_sub hp hp' _ _ (η₁ n) ξ₁ hm.le hr₁ ch hb₁n,
    M₂.isSmallIncrement_sub hp hp' _ _ (η₂ n) ξ₂ hm.le hr₂ ch' hb₂n,
    fun hR hl hl' => ⟨he₁ hR _ ?_, he₂ hR _ ?_, hl, hl', ?_⟩⟩
  · rw [hN]
    exact congrArg _ (Prod.ext (zero_add _) (add_sub_cancel ξ₁.1 (η₁ n).1))
  · rw [hN']
    exact congrArg _ (Prod.ext (zero_add _) (add_sub_cancel ξ₂.1 (η₂ n).1))
  · exact cut_overlap_of_rep hp hp' hW hS hT hR hpos ξ₁ (η₁ n) ξ₂ (η₂ n) (b₁ n) (b₂ n) hov

end Pair

end BorderedFloer.Isotopy
