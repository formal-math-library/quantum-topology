/-
Lemmas only: small translates and fingers keep the outer generators of inner pairs.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerTheory.SuturedRefined.Dual.Proofs.Selected
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.Proofs.Step
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.OuterPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Proofs.Capped
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.Phases

/-!
# Small moves and outer generators

Small translates and small fingers have partners on all closed sets of generators that correspond
along their shifts.  So the relation of outer generators passes through them as soon as the pairs
are realised together and corresponding generators are outer together; this holds as well for
moves of the lower circles, by interchanging the families.

## Main results

* `FarFloer.Sutured.Nodes.isInnerTranslateInvariant_outerRelated`,
  `FarFloer.Sutured.Nodes.isInnerFingerInvariant_outerRelated`: moves of the upper circles.
* `FarFloer.Sutured.Nodes.isInnerTranslateInvariant_swapRel_outerRelated`,
  `FarFloer.Sutured.Nodes.isInnerFingerInvariant_swapRel_outerRelated`: moves of the lower ones.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (IsBandShift IsTangencyAt IsTranslateBy swapPoint)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FarFloer.Sutured.Nodes

variable {D : BasedDiagram} {X : Set D.Surface}

/-- Small parameters of translates and fingers. -/
theorem eventually_norm_lt (s : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ‖((c * s, (0 : ℝ)) : ℝ × ℝ)‖ < e ∧ ‖((-(c * s), (0 : ℝ)) : ℝ × ℝ)‖ < e := by
  have h : Tendsto (fun c : ℝ => |c * s|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
  filter_upwards [h.eventually_lt_const he] with c hc
  simpa [Prod.norm_def, he] using hc

/-- Bands off a set are bands off any part of it. -/
theorem isBandFamily_mono {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}
    {K K' : Set S} {G : n → ℝ × ℝ → S} (h : IsBandFamily K G) (hK : K' ⊆ K) : IsBandFamily K' G :=
  ⟨h.isBand, h.eq_of_apply_eq, fun i p hp hmem => h.notMem i p hp (hK hmem)⟩

/-- The families of circles of `D` are those of a diagram on its surface with its basepoints. -/
theorem isDiagramFamily_withCircles {a b c : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hx : CurveFamily.Crosses a b}
    (h : IsDiagramFamily D c) : IsDiagramFamily (withCircles ha hb hx) c :=
  ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩

/-- Partners of two inner pairs give partners of the interchanged pairs. -/
theorem hasSelectedPartners_swap {p q : CirclePair D} (hp : IsInnerPair D X p)
    (hq : IsInnerPair D X q)
    {S : Set (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses).Generator}
    {S' : Set (withCircles hq.swap.lower hq.swap.upper hq.swap.crosses).Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (h : HasSelectedPartners (withCircles hp.lower hp.upper hp.crosses)
        (withCircles hq.lower hq.upper hq.crosses) ((swapPoint _ _).symm ⁻¹' S)
        ((swapPoint _ _).symm ⁻¹' S')) :
    HasSelectedPartners (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses)
      (withCircles hq.swap.lower hq.swap.upper hq.swap.crosses) S S' :=
  hasSelectedPartners_of_dual (hasHatSquareZero (BasedDiagram.isAdmissible_dual hp.swap.admissible))
    (hasHatSquareZero hq.swap.admissible) hS hS' h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {B : BalancedDiagram γ} {K : Set B.Surface}
  {C : B.Capping K} {hs : 0 < B.size} {S : DecomposingSurface γ}

/-- **Small translates of the upper circles keep the outer generators.** -/
theorem isInnerTranslateInvariant_outerRelated
    (hclosed : ∀ {p} (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p),
      IsClassClosed (pairOuter S hp))
    (hreal : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed),
      IsBandFamily C.map.targetᶜ G → ∃ e > 0, ∀ v v' : ℝ × ℝ, ‖v‖ < e → ‖v'‖ < e →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v) →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v') →
        (∃ E, IsRealisedBy (hs := hs) (a, bandCurve G v) E) →
          ∃ E, IsRealisedBy (hs := hs) (a, bandCurve G v') E)
    (hclass : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed)
      (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G 0)),
      IsBandFamily C.map.targetᶜ G →
      ∃ U : C.Closed → Set C.Closed,
        (∀ x ∈ circleSet a ∩ circleSet (bandCurve G 0), U x ∈ 𝓝 x) ∧
        ∀ᶠ c in 𝓝[≠] (0 : ℝ),
          ∀ (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c, 0)))
            (T : C.Closed → C.Closed),
            (∀ x ∈ circleSet a ∩ circleSet (bandCurve G 0), T x ∈ U x) →
            ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ (OuterRelated S) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G hp hQ hwit hG hoff
  obtain ⟨e, he, hiff⟩ := hreal a G (isBandFamily_mono hG subset_union_left)
  obtain ⟨U, hU, hout⟩ := hclass a G hp (isBandFamily_mono hG subset_union_left)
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
  refine ⟨hp, hq, ⟨hiff 0 _ (by simpa using he) hnc hp hq, hiff _ 0 hnc (by simpa using he) hq hp⟩,
    fun E _ => ?_⟩
  exact hpart (pairOuter S hp) (pairOuter S hq) (hclosed hp) (hclosed hq) (hout' hq T hT)

/-- **Small translates of the lower circles keep the outer generators.** -/
theorem isInnerTranslateInvariant_swapRel_outerRelated
    (hclosed : ∀ {p} (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p),
      IsClassClosed (pairOuter S hp))
    (hreal : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed),
      IsBandFamily C.map.targetᶜ G → ∃ e > 0, ∀ v v' : ℝ × ℝ, ‖v‖ < e → ‖v'‖ < e →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v, a) →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v', a) →
        (∃ E, IsRealisedBy (hs := hs) (bandCurve G v, a) E) →
          ∃ E, IsRealisedBy (hs := hs) (bandCurve G v', a) E)
    (hclass : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed)
      (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G 0, a)),
      IsBandFamily C.map.targetᶜ G →
      ∃ U : C.Closed → Set C.Closed,
        (∀ x ∈ circleSet a ∩ circleSet (bandCurve G 0), U x ∈ 𝓝 x) ∧
        ∀ᶠ c in 𝓝[≠] (0 : ℝ),
          ∀ (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c, 0), a))
            (T : C.Closed → C.Closed),
            (∀ x ∈ circleSet a ∩ circleSet (bandCurve G 0), T x ∈ U x) →
            ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ
      (swapRel (OuterRelated S)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G hp hQ hwit hG hoff
  obtain ⟨e, he, hiff⟩ := hreal a G (isBandFamily_mono hG subset_union_left)
  obtain ⟨U, hU, hout⟩ := hclass a G hp.swap (isBandFamily_mono hG subset_union_left)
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
  refine ⟨hp.swap, hq.swap, ⟨hiff 0 _ (by simpa using he) hnc hp.swap hq.swap,
    hiff _ 0 hnc (by simpa using he) hq.swap hp.swap⟩, fun E _ => ?_⟩
  have hcl := hclosed hp.swap
  have hcl' := hclosed hq.swap
  obtain ⟨h₁, h₂⟩ := hpart _ _ (IsClassClosed.swap hcl) (IsClassClosed.swap hcl')
    fun x v h => hout' hq.swap T hT _ _ h
  exact ⟨hasSelectedPartners_swap hp hq hcl hcl' h₁, hasSelectedPartners_swap hq hp hcl' hcl h₂⟩

/-- **Small fingers of the upper circles keep the outer generators.** -/
theorem isInnerFingerInvariant_outerRelated
    (hclosed : ∀ {p} (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p),
      IsClassClosed (pairOuter S hp))
    (hreal : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed),
      IsBandFamily C.map.targetᶜ G → ∃ e > 0, ∀ v v' : ℝ × ℝ, ‖v‖ < e → ‖v'‖ < e →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v) →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v') →
        (∃ E, IsRealisedBy (hs := hs) (a, bandCurve G v) E) →
          ∃ E, IsRealisedBy (hs := hs) (a, bandCurve G v') E)
    (hclass : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed)
      (s : ℝ) (i₀ : Fin B.size) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
      Disjoint C.map.targetᶜ (circleSet a ∪ circleSet (bandCurve G 0)) →
      IsBandFamily C.map.targetᶜ G →
      IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ →
      ∃ δ > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ),
        ∀ (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (-(c * s), 0)))
          (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c * s, 0)))
          (T : C.Closed → C.Closed),
          IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
          ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ (OuterRelated S) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G s i₀ u₀ q ρ _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  obtain ⟨e, he, hiff⟩ := hreal a G (isBandFamily_mono hG subset_union_left)
  obtain ⟨δ, hδ, hout⟩ := hclass a G s i₀ u₀ q ρ hX (isBandFamily_mono hG subset_union_left) W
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
  refine ⟨hp, hq, ⟨hiff _ _ hn.2 hn.1 hp hq, hiff _ _ hn.1 hn.2 hq hp⟩, fun E _ => ?_⟩
  exact hpart (pairOuter S hp) (pairOuter S hq) (hclosed hp) (hclosed hq) (hout' hp hq T hT)

/-- **Small fingers of the lower circles keep the outer generators.** -/
theorem isInnerFingerInvariant_swapRel_outerRelated
    (hclosed : ∀ {p} (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p),
      IsClassClosed (pairOuter S hp))
    (hreal : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed),
      IsBandFamily C.map.targetᶜ G → ∃ e > 0, ∀ v v' : ℝ × ℝ, ‖v‖ < e → ‖v'‖ < e →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v, a) →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v', a) →
        (∃ E, IsRealisedBy (hs := hs) (bandCurve G v, a) E) →
          ∃ E, IsRealisedBy (hs := hs) (bandCurve G v', a) E)
    (hclass : ∀ (a : Fin B.size → Circle → C.Closed) (G : Fin B.size → ℝ × ℝ → C.Closed)
      (s : ℝ) (i₀ : Fin B.size) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
      Disjoint C.map.targetᶜ (circleSet a ∪ circleSet (bandCurve G 0)) →
      IsBandFamily C.map.targetᶜ G →
      IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ →
      ∃ δ > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ),
        ∀ (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (-(c * s), 0), a))
          (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c * s, 0), a))
          (T : C.Closed → C.Closed),
          IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
          ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ
      (swapRel (OuterRelated S)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro a Q G s i₀ u₀ q ρ _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  obtain ⟨e, he, hiff⟩ := hreal a G (isBandFamily_mono hG subset_union_left)
  obtain ⟨δ, hδ, hout⟩ := hclass a G s i₀ u₀ q ρ hX (isBandFamily_mono hG subset_union_left) W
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
  refine ⟨hp.swap, hq.swap, ⟨hiff _ _ hn.2 hn.1 hp.swap hq.swap,
    hiff _ _ hn.1 hn.2 hq.swap hp.swap⟩, fun E _ => ?_⟩
  have hcl := hclosed hp.swap
  have hcl' := hclosed hq.swap
  obtain ⟨h₂, h₃⟩ := hpart _ _ (IsClassClosed.swap hcl) (IsClassClosed.swap hcl')
    fun x v h => hout' hp.swap hq.swap T hT _ _ h
  exact ⟨hasSelectedPartners_swap hp hq hcl hcl' h₂, hasSelectedPartners_swap hq hp hcl' hcl h₃⟩

end FarFloer.Sutured.Nodes

end
