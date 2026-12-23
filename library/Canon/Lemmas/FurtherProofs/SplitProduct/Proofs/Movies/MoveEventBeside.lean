/-
A Reidemeister move beside a far still link.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.EventUnion
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.MoveBeside
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Move events beside far still links

Beside a link far enough to the left a move over a disc right of the axis is the move over that
disc of the union: the union of the family of links and the still one has a regular projection
whenever the family has one, and the map acts on the right factor alone.

## Main results

* `FurtherProofs.SplitProduct.exists_time`: a clock that keeps the unit interval and stays in a
  compact one.
* `FurtherProofs.SplitProduct.exists_isMoveEvent_beside`: **the move beside the link.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo Diagram
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A smooth clock that keeps the unit interval and stays within `[-1, 2]`. -/
theorem exists_time :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ Icc (-1 : ℝ) 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ t = t := by
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  refine ⟨fun t => t * β t, contDiff_id.mul β.contDiff, fun t => ?_, fun t ht => ?_⟩
  · by_cases h : β.rOut ≤ dist t (1 / 2)
    · show t * β t ∈ _
      rw [β.zero_of_le_dist h, mul_zero]
      norm_num
    · have h' : |t - 1 / 2| < 3 / 2 := Real.dist_eq t (1 / 2) ▸ not_le.1 h
      rw [abs_lt] at h'
      have h₀ := β.nonneg (x := t)
      have h₁ := β.le_one (x := t)
      constructor <;> rcases le_or_gt 0 t with ht | ht <;> nlinarith
  · show t * β t = t
    rw [β.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    obtain ⟨h₀, h₁⟩ := ht
    constructor <;> show _ ≤ _ <;> linarith

variable {N : ℕ} {k : Type} [CommRing k] {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link}
  {U : Set (ℝ × ℝ)}

/-- **A move beside a far still link.** -/
theorem exists_isMoveEvent_beside {F : GradedChainMap N Y.diagram Y'.diagram 0}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    {t₀ : ℝ} (hF : IsReidemeisterMap U F) (htr : IsTracedBy Y Y' E Φ)
    (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram Y.numComponents,
      P.IsProjectionOf (Φ t))
    (hpos : ∀ p ∈ diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U, 0 < p.1) :
    ∃ b : ℝ, (∀ p ∈ E.carrier, b < p.1 0) ∧ ∀ X : DrawnLink, (∀ x ∈ X.link.carrier, x 0 < b) →
      (∀ e, (X.diagram.tail e).1 < 0) →
        ∃ (Z : EventUnion Y Y' U X) (T : LinkCobordism Z.first.toDrawnLink.link
            Z.last.toDrawnLink.link) (B : Beside X.diagram Y.diagram Z.first.diagram)
          (B' : Beside X.diagram Y'.diagram Z.last.diagram)
          (G : GradedChainMap N Z.first.toDrawnLink.diagram Z.last.toDrawnLink.diagram 0),
          IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩)
              (U := ⟨_, Z.first.toDrawnLink.link⟩) (U' := ⟨_, Z.last.toDrawnLink.link⟩) T
              (LinkCobordism.cylinder X.link) E ∧
            IsMoveEvent N k Z.first.toDrawnLink Z.last.toDrawnLink T (G.homologyMap k) ∧
            B.ActsOnRight B' F G := by
  obtain ⟨m, -, -, hA, -⟩ := id hF
  obtain ⟨σ, hσ, hσI, hσt⟩ := exists_time
  obtain ⟨b₀, -, hZ⟩ := exists_eventUnion hA.2.1 hpos heq
  obtain ⟨c, hc⟩ := exists_levels_bound (L := ⟨_, Y.link⟩) (L' := ⟨_, Y'.link⟩) E
  obtain ⟨b₂, hb₂⟩ := exists_lt_fst (A := ⋃ i, (fun p : ℝ × ℝ => Φ p.1 i p.2) ''
    (Icc (-1) 2 ×ˢ Icc 0 (2 * Real.pi))) (isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (htr.1 i).continuous)
  set b₁ := min b₀ c
  have hbE : ∀ p ∈ E.carrier, b₁ < p.1 0 := fun p hp => (min_le_right _ _).trans_lt (hc p hp)
  refine ⟨min b₁ b₂, fun p hp => (min_le_left _ _).trans_lt (hbE p hp), fun X hX hXd => ?_⟩
  have hX₁ : ∀ x ∈ X.link.carrier, x 0 < b₁ := fun x hx => (hX x hx).trans_le (min_le_left _ _)
  obtain ⟨Z⟩ := hZ X (fun x hx => (hX₁ x hx).trans_le (min_le_left _ _)) hXd
  obtain ⟨T, hT⟩ := Z.exists_cobordism E hX₁ hbE
  obtain ⟨B⟩ := exists_beside Z.besideFirst.sideBySide X.uncoloured Y.uncoloured Z.first.uncoloured
  obtain ⟨B'⟩ := exists_beside Z.besideLast.sideBySide X.uncoloured Y'.uncoloured Z.last.uncoloured
  obtain ⟨G, hG, hzero, hcomp⟩ := exists_isReidemeisterMap_beside B B'
    (fun p hp => hpos p (.inr hp)) hF
  have hfar : ∀ t i j s u, X.link i s ≠ Φ (σ t) j u := fun t i j s u he => by
    have hmem : Φ (σ t) j u ∈ range (Φ (σ t) j) := mem_range_self u
    rw [← ((Φ (σ t)).periodic j).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0,
      zero_add] at hmem
    obtain ⟨v, hv, hvu⟩ := hmem
    have h₁ := hb₂ _ (mem_iUnion.2 ⟨j, (σ t, v), ⟨hσI t, hv⟩, hvu⟩)
    have h₂ := (hX _ (mem_iUnion.2 ⟨i, s, rfl⟩)).trans_le (min_le_right b₁ b₂)
    rw [← he] at h₁
    exact lt_asymm h₁ h₂
  refine ⟨Z, T, B, B', G, hT, ⟨U, G, fun t => X.link.append (Φ (σ t)) (hfar t), t₀, hG, rfl,
    ⟨fun i => ?_, fun t ht x => ?_⟩, Z.eqOn_outside, fun t ht x hx => ?_,
    fun t ht hne => ?_⟩, hzero, hcomp⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Knot.Link.append_castAdd]
      exact (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd
    · simp only [Knot.Link.append_natAdd]
      exact (htr.1 j).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  · rw [Knot.Link.carrier_append, hT.1, hσt t ht]
    exact or_congr Iff.rfl (htr.2 t ht x)
  · rw [Z.besideFirst.carrier_eq, hT.1]
    exact or_congr Iff.rfl (hstill t ht x (Z.image_disc ▸ hx))
  · obtain ⟨P, hP⟩ := hreg (σ t) (by rwa [hσt t ht]) (by rwa [hσt t ht])
    obtain ⟨P₀, hP₀⟩ := X.draws.2.1
    have happ : P₀.Apart P := fun i j s u he => by
      rw [hP₀.1, hP.1] at he
      have h0 : X.link i s 0 = Φ (σ t) j u 0 := by
        simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
      have h₁ : Φ (σ t) j u ∈ (Φ (σ t)).carrier := mem_iUnion.2 ⟨j, u, rfl⟩
      rw [hσt t ht] at h₁ h0
      have h₂ := hbE _ ((htr.2 t ht _).2 h₁)
      have h₃ := (hX _ (mem_iUnion.2 ⟨i, s, rfl⟩)).trans_le (min_le_left b₁ b₂)
      linarith
    exact ⟨_, PlaneDiagram.isProjectionOf_beside (h := happ) hP₀ hP (hfar t)⟩

end FurtherProofs.SplitProduct

end
