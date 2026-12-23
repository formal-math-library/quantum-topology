/-
Lemmas only: small translates and fingers keep the chosen generators of inner pairs.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Pairs
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.Bands

/-!
# Small moves and chosen generators

Small waves in bands are realised together, and short translations of the crossings keep the
structures.  So small translates and small fingers of either family of circles relate inner pairs
for every set of `Spin^c` structures, when classes of crossings depend on the curves only.

## Main results

* `FurtherTheory.SuturedGraded.isInnerTranslateInvariant_relatedIn`,
  `FurtherTheory.SuturedGraded.isInnerFingerInvariant_relatedIn`: moves of the upper circles.
* `FurtherTheory.SuturedGraded.isInnerTranslateInvariant_swapRel_relatedIn`,
  `FurtherTheory.SuturedGraded.isInnerFingerInvariant_swapRel_relatedIn`: moves of the lower ones.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured
open FarFloer.Sutured.Nodes
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (IsBandShift IsTangencyAt IsTranslateBy swapPoint)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc} {K' : Set C.Closed}
  {a : Fin D.size → Circle → C.Closed} {G : Fin D.size → ℝ × ℝ → C.Closed}
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- **A small translate of the cores keeps the chosen generators.** -/
theorem exists_nhds_pairIn_translate (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G 0)) :
    ∃ U : C.Closed → Set C.Closed,
      (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), U z ∈ 𝓝 z) ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ),
        ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c, 0)),
        ∀ T : C.Closed → C.Closed,
        (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), T z ∈ U z) →
        ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq) := by
  obtain ⟨U, hU, hev⟩ := exists_nhds_classes_translate hfield hG hK hp
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hG hK
  refine ⟨U, hU, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hev, eventually_norm_lt 1 hε] with c hc hcε hq T hT x v ⟨r, _, hr, hr'⟩
  rw [mul_one] at hcε
  have hrA := (generator_points hp x hr).2
  refine pairIn_iff_of_classes hp hq (hiff 0 (c, 0) (by simpa using hε) hcε.1 hp hq) x v hr hr'
    fun E E' hE hE' => hc hq E E' hE hE' r T hrA fun k => hT _ (hrA (mem_range_self k))

/-- **A small translate of the cores keeps the chosen generators**, for the interchanged pairs. -/
theorem exists_nhds_pairIn_translate_swap (hG : IsBandFamily K' G)
    (hK : C.map.targetᶜ ⊆ K')
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G 0, a)) :
    ∃ U : C.Closed → Set C.Closed,
      (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), U z ∈ 𝓝 z) ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ),
        ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c, 0), a),
        ∀ T : C.Closed → C.Closed,
        (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), T z ∈ U z) →
        ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq) := by
  have hγ := γ.isReversal_reversed
  obtain ⟨U, hU, hev⟩ := exists_nhds_classes_translate (C := reversedCapping C hγ) (hs := hs)
    (fun h => hasClassAt_congr_reversal hγ hfield h) hG hK (hp.reversed hγ)
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hG hK
  refine ⟨U, hU, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hev, eventually_norm_lt 1 hε] with c hc hcε hq T hT x v ⟨r, _, hr, hr'⟩
  rw [mul_one] at hcε
  have hrA : range r ⊆ circleSet a ∩ circleSet (bandCurve G 0) :=
    inter_comm (circleSet (bandCurve G 0)) _ ▸ (generator_points hp x hr).2
  refine pairIn_iff_of_classes hp hq (hiff 0 (c, 0) (by simpa using hε) hcε.1 hp hq) x v hr hr'
    fun E E' hE hE' s s' hs' hs'' => spincReversal_injective hγ ?_
  exact hc (hq.reversed hγ) _ _ (hE.reversed hγ) (hE'.reversed hγ) r T hrA
    (fun k => hT _ (hrA (mem_range_self k))) _ _ (hasClassAt_reversal hγ hs')
    (hasClassAt_reversal hγ hs'')

/-- **A small finger keeps the chosen generators.** -/
theorem exists_delta_pairIn_finger (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (-(c * s), 0)),
      ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c * s, 0)),
      ∀ T, IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
      ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq) := by
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hG hK
  have hsmall := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (eventually_norm_lt s (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num)))
  by_cases hex : ∃ t : ℝ, |t| < 1 / 4 ∧
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (t, 0)) ∧
      ∃ E, IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (t, 0)) E
  · obtain ⟨t, ht, h₀, E₀, hE₀⟩ := hex
    obtain ⟨δ, hδ, hev⟩ := exists_delta_classes_finger hfield hG hK W ht h₀ hE₀
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev, hsmall] with c hc hcε hp hq T hT x v ⟨r, hra, hr, hr'⟩
    exact pairIn_iff_of_classes hp hq (hiff _ _ (hcε.2.trans_le (min_le_left _ _))
      (hcε.1.trans_le (min_le_left _ _)) hp hq) x v hr hr' fun E E' hE hE' =>
        hc hp hq E E' hE hE' T hT r hra ((generator_points hp x hr).2.trans inter_subset_right)
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hsmall] with c hcε hp hq T _ x v _
    have hlt : ∀ w : ℝ, ‖(w, (0 : ℝ))‖ < min ε (1 / 4) → |w| < 1 / 4 := fun w hw =>
      (le_max_left _ _).trans_lt (hw.trans_le (min_le_right _ _))
    exact iff_of_true (fun E hE => absurd ⟨_, hlt _ hcε.2, hp, E, hE⟩ hex)
      fun E hE => absurd ⟨_, hlt _ hcε.1, hq, E, hE⟩ hex

/-- **A small finger keeps the chosen generators**, for the interchanged pairs. -/
theorem exists_delta_pairIn_finger_swap (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (-(c * s), 0), a),
      ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c * s, 0), a),
      ∀ T, IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
      ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq) := by
  have hγ := γ.isReversal_reversed
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hG hK
  have hsmall := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (eventually_norm_lt s (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num)))
  by_cases hex : ∃ t : ℝ, |t| < 1 / 4 ∧
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (t, 0), a) ∧
      ∃ E, IsRealisedBy (C := C) (hs := hs) (bandCurve G (t, 0), a) E
  · obtain ⟨t, ht, h₀, E₀, hE₀⟩ := hex
    obtain ⟨δ, hδ, hev⟩ := exists_delta_classes_finger (C := reversedCapping C hγ) (hs := hs)
      (fun h => hasClassAt_congr_reversal hγ hfield h) hG hK W ht (h₀.reversed hγ)
      (hE₀.reversed hγ)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev, hsmall] with c hc hcε hp hq T hT x v ⟨r, hra, hr, hr'⟩
    refine pairIn_iff_of_classes hp hq (hiff _ _ (hcε.2.trans_le (min_le_left _ _))
      (hcε.1.trans_le (min_le_left _ _)) hp hq) x v hr hr'
      fun E E' hE hE' sp sp' hsp hsp' => spincReversal_injective hγ ?_
    exact hc (hp.reversed hγ) (hq.reversed hγ) _ _ (hE.reversed hγ) (hE'.reversed hγ) T hT r hra
      ((generator_points hp x hr).2.trans inter_subset_left) _ _ (hasClassAt_reversal hγ hsp)
      (hasClassAt_reversal hγ hsp')
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hsmall] with c hcε hp hq T _ x v _
    have hlt : ∀ w : ℝ, ‖(w, (0 : ℝ))‖ < min ε (1 / 4) → |w| < 1 / 4 := fun w hw =>
      (le_max_left _ _).trans_lt (hw.trans_le (min_le_right _ _))
    exact iff_of_true (fun E hE => absurd ⟨_, hlt _ hcε.2, hp, E, hE⟩ hex)
      fun E hE => absurd ⟨_, hlt _ hcε.1, hq, E, hE⟩ hex

/-- **Small translates of the upper circles keep the chosen generators.** -/
theorem isInnerTranslateInvariant_relatedIn :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ (RelatedIn O) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G hp hQ hwit hG hoff
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨U, hU, hout⟩ := exists_nhds_pairIn_translate (O := O) hfield hGC subset_rfl hp
  have hev := eventually_hasSelectedPartners_translate
    (D := withCircles hp.lower hp.upper hp.crosses)
    (Isotopy.hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide))
    (isDiagramFamily_withCircles hp.upper) hp.crosses hQ hwit
    (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) hoff hU
  filter_upwards [hev, hout, ((eventually_norm_lt 1 he).filter_mono nhdsWithin_le_nhds)]
    with c hc hout' hn hq
  have hnc : ‖((c, (0 : ℝ)) : ℝ × ℝ)‖ < e := by simpa using hn.1
  obtain ⟨T, hT, -, hpart⟩ := hc (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact ⟨hp, hq, hiff 0 _ (by simpa using he) hnc hp hq, fun E _ =>
    hpart (pairIn O hp) (pairIn O hq) (isClassClosed_pairIn hfield hp)
      (isClassClosed_pairIn hfield hq) (hout' hq T hT)⟩

/-- **Small translates of the lower circles keep the chosen generators.** -/
theorem isInnerTranslateInvariant_swapRel_relatedIn :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ
      (swapRel (RelatedIn O)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G hp hQ hwit hG hoff
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨U, hU, hout⟩ := exists_nhds_pairIn_translate_swap (O := O) hfield hGC subset_rfl hp.swap
  have hev := eventually_hasSelectedPartners_translate
    (D := withCircles hp.lower hp.upper hp.crosses)
    (Isotopy.hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide))
    (isDiagramFamily_withCircles hp.upper) hp.crosses hQ hwit
    (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) hoff hU
  filter_upwards [hev, hout, ((eventually_norm_lt 1 he).filter_mono nhdsWithin_le_nhds)]
    with c hc hout' hn hq
  have hnc : ‖((c, (0 : ℝ)) : ℝ × ℝ)‖ < e := by simpa using hn.1
  obtain ⟨T, hT, -, hpart⟩ := hc (isDiagramFamily_withCircles hq.upper) hq.crosses
  refine ⟨hp.swap, hq.swap, hiff 0 _ (by simpa using he) hnc hp.swap hq.swap, fun E _ => ?_⟩
  have hcl := isClassClosed_pairIn (O := O) hfield hp.swap
  have hcl' := isClassClosed_pairIn (O := O) hfield hq.swap
  obtain ⟨h₁, h₂⟩ := hpart _ _ (IsClassClosed.swap hcl) (IsClassClosed.swap hcl')
    fun x v h => hout' hq.swap T hT _ _ h
  exact ⟨hasSelectedPartners_swap hp hq hcl hcl' h₁, hasSelectedPartners_swap hq hp hcl' hcl h₂⟩

/-- **Small fingers of the upper circles keep the chosen generators.** -/
theorem isInnerFingerInvariant_relatedIn :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ (RelatedIn O) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G s i₀ u₀ q ρ _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨δ, hδ, hout⟩ :=
    exists_delta_pairIn_finger (hs := hs) (O := O) hfield hGC subset_rfl W
  have hG' := isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)
  have hev := eventually_hasSelectedPartners_finger
    (D := withCircles h₁.lower h₁.upper h₁.crosses) (fun P hP => hasHatSquareZero hP)
    (isDiagramFamily_withCircles hc₀) hQ hwit
    hG' W (hasHatFingerMaps_of_signedEnds (fun Δ _ =>
      hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide)) hasHatSignedEnds hQ hwit hG' W) hδ
  filter_upwards [hev, hout, ((eventually_norm_lt s he).filter_mono nhdsWithin_le_nhds)]
    with c hc hout' hn hp hq
  obtain ⟨T, hT, -, hpart⟩ := hc (isDiagramFamily_withCircles hp.upper) hp.crosses
    (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact ⟨hp, hq, hiff _ _ hn.2 hn.1 hp hq, fun E _ =>
    hpart (pairIn O hp) (pairIn O hq) (isClassClosed_pairIn hfield hp)
      (isClassClosed_pairIn hfield hq) (hout' hp hq T hT)⟩

/-- **Small fingers of the lower circles keep the chosen generators.** -/
theorem isInnerFingerInvariant_swapRel_relatedIn :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ (swapRel (RelatedIn O)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G s i₀ u₀ q ρ _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨δ, hδ, hout⟩ :=
    exists_delta_pairIn_finger_swap (hs := hs) (O := O) hfield hGC subset_rfl W
  have hG' := isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)
  have hev := eventually_hasSelectedPartners_finger
    (D := withCircles h₁.lower h₁.upper h₁.crosses) (fun P hP => hasHatSquareZero hP)
    (isDiagramFamily_withCircles hc₀) hQ hwit
    hG' W (hasHatFingerMaps_of_signedEnds (fun Δ _ =>
      hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide)) hasHatSignedEnds hQ hwit hG' W) hδ
  filter_upwards [hev, hout, ((eventually_norm_lt s he).filter_mono nhdsWithin_le_nhds)]
    with c hc hout' hn hp hq
  obtain ⟨T, hT, -, hpart⟩ := hc (isDiagramFamily_withCircles hp.upper) hp.crosses
    (isDiagramFamily_withCircles hq.upper) hq.crosses
  refine ⟨hp.swap, hq.swap, hiff _ _ hn.2 hn.1 hp.swap hq.swap, fun E _ => ?_⟩
  have hcl := isClassClosed_pairIn (O := O) hfield hp.swap
  have hcl' := isClassClosed_pairIn (O := O) hfield hq.swap
  obtain ⟨h₂, h₃⟩ := hpart _ _ (IsClassClosed.swap hcl) (IsClassClosed.swap hcl')
    fun x v h => hout' hp.swap hq.swap T hT _ _ h
  exact ⟨hasSelectedPartners_swap hp hq hcl hcl' h₂, hasSelectedPartners_swap hq hp hcl' hcl h₃⟩

end FurtherTheory.SuturedGraded

end
