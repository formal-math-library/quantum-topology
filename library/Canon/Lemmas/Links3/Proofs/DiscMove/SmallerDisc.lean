import Canon.Bridge.Proofs.Knot.Movie.MoveRelations
import Canon.Lemmas.Links3.Proofs.DiscMove.ArcSides

/-!
# Drawn moves over a smaller disc

A Reidemeister move that is drawn over a set, and takes place in a round disc inside it, is drawn
over the open disc.

## Main definitions

* `Published3.Links.DiscMove.PassesTwice`: the arcs that pass a crossing pass crossings twice.

## Main results

* `Published3.Links.DiscMove.isDrawnOver_of_subset`.
-/

noncomputable section

open Set Real
open scoped Manifold
open Canon (openRoundDisc)
open Canon.LinkHomology (ReidemeisterMove)
open Diagram (PlaneDiagram coordPairL)
open Diagram.PlaneDiagram (InArc)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L'.toPeriodOne}

/-- Where the diagram has a crossing, a visit is drawn. -/
theorem exists_sameParam_strand (hL : E.IsProjectionOf L) {i : Fin n} {u : ℝ}
    (hu : E i u ∈ E.crossings) :
    ∃ x, Canon.SameParam (V.strand x) (i, u / (2 * π)) := by
  rw [← mul_div_cancel₀ u (show 2 * π ≠ 0 by positivity)] at hu
  exact V.exists_sameParam_strand ((Diagram.isDoublePoint_toPeriodOne_iff hL i _).2 hu)

/-- A crossing of the drawing is a crossing of the diagram. -/
theorem exists_mem_crossings (hL : E.IsProjectionOf L) (d : Fin D.numCrossings) :
    ∃ p ∈ E.crossings, coordPairL p = V.crossingPoint d := by
  have hx : Canon.SameParam (V.strand (d, true))
      ((V.strand (d, true)).1, (V.strand (d, true)).2) := ⟨rfl, 0, by simp⟩
  exact ⟨_, (Diagram.isDoublePoint_toPeriodOne_iff hL _ _).1 (V.isDoublePoint_of_sameParam hx),
    (Diagram.shadow_toPeriodOne hL _ _).symm.trans (V.shadow_eq_crossingPoint hx)⟩

/-- The crossings of the diagram are those of the drawing. -/
theorem mem_crossings_iff (hL : E.IsProjectionOf L) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ E.crossings ↔ ∃ d, V.crossingPoint d = coordPairL p := by
  constructor
  · rintro hc
    obtain ⟨i, -, s, -, rfl, -⟩ := id hc
    obtain ⟨x, hx⟩ := exists_sameParam_strand (V := V) hL hc
    refine ⟨x.1, ?_⟩
    rw [← V.shadow_eq_crossingPoint hx, Diagram.shadow_toPeriodOne hL,
      mul_div_cancel₀ _ (by positivity)]
  · rintro ⟨d, hd⟩
    obtain ⟨q, hq, he⟩ := exists_mem_crossings (V := V) hL d
    exact Diagram.coordPairL_injective (he.trans hd) ▸ hq

/-- An arc of the disc that passes a crossing of the diagram passes another one, or the same one a
second time. -/
def PassesTwice (E : PlaneDiagram n) (A : ι → Fin n × ℝ × ℝ) : Prop :=
  ∀ κ, ∀ u ∈ Ioo (A κ).2.1 (A κ).2.2, E (A κ).1 u ∈ E.crossings →
    ∃ v ∈ Ioo (A κ).2.1 (A κ).2.2, u ≠ v ∧ E (A κ).1 v ∈ E.crossings

/-- The sides of a move drawn over a larger set are drawn over the disc, if its crossings are in the
disc and the arcs there pass two visits each. -/
theorem HasSides.edgeInside {U : Set (ℝ × ℝ)} {I : Finset (Fin D.numCrossings)}
    {S : Fin D.numCrossings × Fin 4 → Prop} (hs : HasSides V U I S) (h : MeetsInArcs E c r A)
    (hr : 0 < r) (hL : E.IsProjectionOf L) (h2 : PassesTwice E A)
    (hU : openRoundDisc (coordPairL c) r ⊆ U)
    (hI : ∀ d ∈ I, V.crossingPoint d ∈ openRoundDisc (coordPairL c) r)
    {x : Fin D.numCrossings × Fin 4} (hx : S x) :
    V.EdgeInside x (openRoundDisc (coordPairL c) r) := by
  have hxI := hs.mem_of_side x hx
  obtain ⟨κ, u, hu⟩ := h.exists_passedAt hr hL (x := D.visitOfSlot x) (hI _ hxI)
  obtain ⟨v, hv, hne, hc⟩ := h2 κ u hu.1 ((mem_crossings_iff hL).2 ⟨_, (hu.apply_eq hL).symm⟩)
  obtain ⟨y, hy⟩ := exists_sameParam_strand (V := V) hL hc
  have hin := hu.edgeInside h hr hL (y := y) ⟨hv, hy⟩ hne
  have hslot : (x.1, D.sideSlot (D.visitOfSlot x) (D.isOutgoing x)) = x := by
    cases ho : D.isOutgoing x
    · exact D.inSlot_visitOfSlot ho
    · exact D.outSlot_visitOfSlot ho
  by_cases ho : decide (u < v) = D.isOutgoing x
  · rw [ho] at hin
    exact hslot ▸ hin
  · have hS := hs.of_inside (x.1, D.sideSlot (D.visitOfSlot x) (decide (u < v))) hxI
      fun p hp => subset_closure (hU (hin p hp))
    rw [Bool.eq_not.2 ho, ← D.sideSlot_add_two] at hS
    exact absurd hS (hs.not_opposite (x.1, D.sideSlot (D.visitOfSlot x) (D.isOutgoing x))
      (hslot.symm ▸ hx))

/-- **A move drawn over a larger set is drawn over the disc in which it takes place.** -/
theorem isDrawnOver_of_subset {m : ReidemeisterMove D D'} {U : Set (ℝ × ℝ)}
    {T : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hm : m.IsDrawnOver V V' U) (hT : m.PairsPlaces V V' T)
    (hTU : T ⊆ openRoundDisc (coordPairL c) r ×ˢ openRoundDisc (coordPairL c) r)
    (hU : openRoundDisc (coordPairL c) r ⊆ U) (h : ChangedInArcs E E' c r A) (hr : 0 < r)
    (hL : E.IsProjectionOf L) (hL' : E'.IsProjectionOf L')
    (hsame : ∀ j u, (¬ ∃ κ, InArc (A κ).1 (A κ).2.1 (A κ).2.2 j u) → L' j u = L j u)
    (h2 : PassesTwice E A) (h2' : PassesTwice E' A) :
    m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r) := by
  obtain ⟨⟨hout, hin, hin', hcirc, -⟩, -, -, hold, hnew⟩ :=
    (ReidemeisterMove.isDrawnOver_iff_footprint m).1 hm
  have hs := hasSides_old hm
  have hs' := hasSides_new hm
  have hI : ∀ d ∈ m.innerOld, V.crossingPoint d ∈ openRoundDisc (coordPairL c) r := fun d hd => by
    obtain ⟨d', hd', -⟩ := m.existsUnique_stepRel_crossing d
    rcases (hm.crossing_facts hd').2 with ⟨-, hn, -⟩ | ⟨-, -, hp⟩
    exacts [absurd (subset_closure (hin d hd)) hn, (hTU (hp T hT)).1]
  have hI' : ∀ d ∈ m.innerNew, V'.crossingPoint d ∈ openRoundDisc (coordPairL c) r := by
    intro d hd
    by_contra hn
    have hmem : ∀ {i : Fin n} {u : ℝ}, coordPairL (E' i u) = V'.crossingPoint d →
        E' i u = E i u := fun {i u} he => (h.same i u fun hκ => hn (he ▸
      (mem_openRoundDisc_iff hr).2 ((h.right.meetsDisc.2 i u).2 hκ))).1
    obtain ⟨p, ⟨i, j, s, t, hi, hj, hne⟩, hp⟩ := exists_mem_crossings (V := V') hL' d
    obtain ⟨d₀, hd₀⟩ := (mem_crossings_iff (V := V) hL).1 ⟨i, j, s, t, hmem (hi ▸ hp) ▸ hi,
      hmem (hj ▸ hp) ▸ hj, hne⟩
    rw [hp] at hd₀
    exact hn (hd₀ ▸ hI d₀ (hs.mem_of_closure d₀ (subset_closure (hd₀ ▸ hin' d hd))))
  refine (ReidemeisterMove.isDrawnOver_iff_footprint m).2
    ⟨⟨fun d hd => ⟨(hout d hd).1, fun hc => (hout d hd).2.1 (closure_mono hU hc),
      (hout d hd).2.2⟩, hI, hI', fun k => ?_, ?_⟩,
    fun x hx => hs.edgeInside h.left hr hL h2 hU hI hx,
    fun x hx => hs'.edgeInside h.right hr hL' h2' hU hI' hx,
    fun x hx hc => hold x (hU hx) fun p hp => closure_mono hU (hc p hp),
    fun x hx hc => hnew x (hU hx) fun p hp => closure_mono hU (hc p hp)⟩
  · obtain ⟨p, p', hp, hp', hn, he⟩ := hcirc k
    exact ⟨p, p', hp, hp', fun hm => hn (hU hm), he⟩
  · have key : ∀ {F : PlaneDiagram n} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
        MeetsInArcs F c r A → F.IsProjectionOf K → ∀ (i : Fin n) (t : ℝ),
        K.toPeriodOne.curve i t ∉ Canon.cylinderOver (openRoundDisc (coordPairL c) r) →
        L'.toPeriodOne.curve i t = L.toPeriodOne.curve i t := fun {F K} hF hK i t hn =>
      hsame i _ fun hκ => hn (by
        show K.toPeriodOne.shadow i t ∈ openRoundDisc (coordPairL c) r
        rw [Diagram.shadow_toPeriodOne hK]
        exact (mem_openRoundDisc_iff hr).2 ((hF.meetsDisc.2 i _).2 hκ))
    refine Subset.antisymm ?_ ?_ <;> rintro x ⟨hx, hn⟩ <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    · exact ⟨mem_iUnion.2 ⟨i, t, key h.left hL i t hn⟩, hn⟩
    · exact ⟨mem_iUnion.2 ⟨i, t, (key h.right hL' i t hn).symm⟩, hn⟩

end Published3.Links.DiscMove
