import Canon.Lemmas.Links3.Proofs.DiscMove.ArcsOfMove
import Canon.Lemmas.Links3.Proofs.DiscMove.LinksOver

/-!
# Moves of plane diagrams as drawn moves

If two plane diagrams differ by a Reidemeister move in a round disc, two links over them that agree
off the disc have drawings that differ by a drawn Reidemeister move over the open disc.

## Main definitions

* `Published3.Links.DiscMove.DifferByMove`: links with drawings that differ by a move.
* `Published3.Links.DiscMove.HasDrawnMove`: plane diagrams that have such links.

## Main results

* `Published3.Links.DiscMove.differByMove_of_addsKink`, `differByMove_of_addsBigon`,
  `differByMove_of_slidesTriangle`.
* `Published3.Links.DiscMove.hasDrawnMove_of_changedInDisc`: there are links that agree off the
  disc.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff
open Canon (openRoundDisc CurveFamily)
open Canon.LinkHomology (ReidemeisterMove)
open Diagram (PlaneDiagram coordPairL)
open Diagram.PlaneDiagram (AddsKink AddsBigon SlidesTriangle ChangedInDisc)

namespace Published3.Links.DiscMove

variable {n : ℕ} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The links `L` and `L'` have drawings that differ by a Reidemeister move over the open disc with
centre `c` and radius `r`, and also over a larger one, outside of which every component has a
point. -/
def DifferByMove (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (D D' : Canon.LinkDiagram) (V : D.Drawing L.toPeriodOne) (V' : D'.Drawing L'.toPeriodOne)
    (m : ReidemeisterMove D D') (r' : ℝ), m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r) ∧
      m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r') ∧
      Canon.roundDisc (coordPairL c) r ⊆ openRoundDisc (coordPairL c) r' ∧
      ∀ i, ∃ t, L.toPeriodOne.shadow i t ∉ closure (openRoundDisc (coordPairL c) r') ∧
        L'.toPeriodOne.shadow i t ∉ closure (openRoundDisc (coordPairL c) r')

/-- The diagrams `E` and `E'` are the projections of two links with drawings that differ by a
Reidemeister move over the open disc with centre `c` and radius `r`. -/
def HasDrawnMove (E E' : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D D' : Canon.LinkDiagram)
    (V : D.Drawing L.toPeriodOne) (V' : D'.Drawing L'.toPeriodOne) (m : ReidemeisterMove D D'),
    E.IsProjectionOf L ∧ E'.IsProjectionOf L' ∧
      m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r)

/-- A moving link has a diagram at a time when it is a link with that projection. -/
theorem draws_ofLinks {Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2) {τ : ℝ}
    (hE : E.IsProjectionOf (Φ τ)) : (CurveFamily.ofLinks hΦ).Draws τ E :=
  ⟨fun i _ => congrArg coordPairL (hE.1 i _).symm, fun i j _ _ he hne => hE.2 i j _ _ he hne⟩

/-- **Links whose diagrams differ by a move on arcs have drawings that differ by a move over the
disc**, if a link that moves from one to the other has such drawings over a larger disc. -/
theorem differByMove_of_hasMoveOver (hL : E.IsProjectionOf L) (hL' : E'.IsProjectionOf L')
    (hsame : ∀ j u, E j u ∉ Metric.ball c r → L' j u = L j u)
    (h : ∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ),
      MovesArcs E E' c r A ∧ PassesTwice E A ∧ PassesTwice E' A) (hr : 0 < r)
    (hdiag : ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      E.IsDiagramOf K ↔ E'.IsDiagramOf K) {T : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hTU : T ⊆ openRoundDisc (coordPairL c) r ×ˢ openRoundDisc (coordPairL c) r)
    (hmove : ∀ (Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2) (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
      (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1), ((CurveFamily.ofLinks hΦ).link h0).IsGeneric →
      ((CurveFamily.ofLinks hΦ).link h1).IsGeneric → (CurveFamily.ofLinks hΦ).Draws 0 E →
      (CurveFamily.ofLinks hΦ).Draws 1 E' →
      (∀ (j : Fin n) t, E j (2 * π * t) ∉ Metric.closedBall c r →
        (CurveFamily.ofLinks hΦ).height j (1, t) = (CurveFamily.ofLinks hΦ).height j (0, t)) →
      (CurveFamily.ofLinks hΦ).HasMoveOver h0 h1 (coordPairL c) r T) : DifferByMove L L' c r := by
  obtain ⟨q, A, h, h2, h2'⟩ := h
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := hL'.isDiagramOf_iff_isotopic.1 ((hdiag L).1 hL.isDiagramOf)
  have hΦ' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2 := fun i => by
    have := hΦ i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have key : ∀ M M' : Canon.Link, M = (Φ 0).toPeriodOne → M' = (Φ 1).toPeriodOne →
      (∃ (r' : ℝ) (D D' : Canon.LinkDiagram) (V : D.Drawing M) (V' : D'.Drawing M')
        (m : ReidemeisterMove D D'),
        Canon.roundDisc (coordPairL c) r ⊆ openRoundDisc (coordPairL c) r' ∧
          (∀ i, ∃ t, (Φ 0).toPeriodOne.shadow i t ∉ closure (openRoundDisc (coordPairL c) r') ∧
            (Φ 1).toPeriodOne.shadow i t ∉ closure (openRoundDisc (coordPairL c) r')) ∧
          m.IsDrawnOver V V' (openRoundDisc (coordPairL c) r') ∧ m.PairsPlaces V V' T) →
      DifferByMove (Φ 0) (Φ 1) c r := by
    rintro _ _ rfl rfl ⟨r', D, D', V, V', m, hsub, hout, hm, hT⟩
    exact ⟨D, D', V, V', m, r', isDrawnOver_of_subset hm hT hTU
      (fun x (hx : _ < r ^ 2) => hsub hx.le) h.changed hr hL hL' (fun j u hu => hsame j u fun hb =>
        hu ((h.changed.left.meetsDisc.2 j u).1 hb)) h2 h2', hm, hsub, hout⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 := CurveFamily.link_ofLinks hΦ' h0
  have e1 := CurveFamily.link_ofLinks hΦ' h1
  obtain ⟨r', D, D', V, V', m, hsub, hout, hm, hT⟩ := hmove Φ hΦ' h0 h1
    (e0 ▸ hL.isGeneric_toPeriodOne) (e1 ▸ hL'.isGeneric_toPeriodOne) (draws_ofLinks hΦ' hL)
    (draws_ofLinks hΦ' hL') fun j t hn => congrArg (· 2) (hsame j _ fun hb =>
      hn (Metric.ball_subset_closedBall hb))
  exact key _ _ e0 e1 ⟨r', D, D', V, V', m, hsub, hout, hm, hT⟩

section Moves

variable (hL : E.IsProjectionOf L) (hL' : E'.IsProjectionOf L')
  (hsame : ∀ j u, E j u ∉ Metric.ball c r → L' j u = L j u)
include hL hL' hsame

/-- A kink is added by a drawn move. -/
theorem differByMove_of_addsKink {i : Fin n} {a b s t : ℝ} (h : AddsKink E E' c r i a b s t) :
    DifferByMove L L' c r :=
  differByMove_of_hasMoveOver hL hL' hsame (exists_movesArcs_of_addsKink h) h.radius_pos
    h.isDiagramOf_iff (empty_subset _) fun _ _ _ _ hg0 hg1 hd0 hd1 hr =>
      CurveFamily.hasMoveOver_of_addsKink hg0 hg1 hd0 hd1 hr h ∅

/-- A strand is pushed over another by a drawn move. -/
theorem differByMove_of_addsBigon {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon E E' c r i j a b a' b' p q) : DifferByMove L L' c r :=
  differByMove_of_hasMoveOver hL hL' hsame (exists_movesArcs_of_addsBigon h) h.radius_pos
    h.isDiagramOf_iff (empty_subset _) fun _ _ _ _ hg0 hg1 hd0 hd1 hr =>
      CurveFamily.hasMoveOver_of_addsBigon hg0 hg1 hd0 hd1 hr h ∅

/-- A strand is moved across a crossing by a drawn move. -/
theorem differByMove_of_slidesTriangle {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    DifferByMove L L' c r := by
  have hr := h.radius_pos
  refine differByMove_of_hasMoveOver hL hL' hsame (T := {(coordPairL (E i x.1),
      coordPairL (E' i x'.1)), (coordPairL (E i y.1), coordPairL (E' i y'.1)),
      (coordPairL (E j z.1), coordPairL (E' j z'.1))}) (exists_movesArcs_of_slidesTriangle h) hr
    h.isDiagramOf_iff ?_ fun _ _ _ _ hg0 hg1 hd0 hd1 hrest =>
      CurveFamily.hasMoveOver_of_slidesTriangle hg0 hg1 hd0 hd1 hrest h
  rintro _ (rfl | rfl | rfl)
  exacts [⟨(mem_openRoundDisc_iff hr).2 h.apply_top_middle_mem_ball,
      (mem_openRoundDisc_iff hr).2 h.reverse.apply_top_middle_mem_ball⟩,
    ⟨(mem_openRoundDisc_iff hr).2 h.apply_top_bottom_mem_ball,
      (mem_openRoundDisc_iff hr).2 h.reverse.apply_top_bottom_mem_ball⟩,
    ⟨(mem_openRoundDisc_iff hr).2 h.apply_middle_bottom_mem_ball,
      (mem_openRoundDisc_iff hr).2 h.reverse.apply_middle_bottom_mem_ball⟩]

end Moves

/-- Diagrams that differ only in the disc are those of two links that agree off the disc. -/
theorem hasDrawnMove_of_changedInDisc {C O : Fin n → ℝ → Prop} (hr : 0 < r)
    (h : ChangedInDisc E E' c r C O)
    (hmove : ∀ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, E.IsProjectionOf L →
      E'.IsProjectionOf L' → (∀ j u, E j u ∉ Metric.ball c r → L' j u = L j u) →
      DifferByMove L L' c r) : HasDrawnMove E E' c r := by
  obtain ⟨L, L', hL, hL', hsame⟩ := exists_links hr h
  obtain ⟨D, D', V, V', m, -, hm, -⟩ := hmove L L' hL hL' fun j u hu => hsame j u fun ho =>
    hu ((h.2.1.2 j u).2 ho)
  exact ⟨L, L', D, D', V, V', m, hL, hL', hm⟩

end Published3.Links.DiscMove
