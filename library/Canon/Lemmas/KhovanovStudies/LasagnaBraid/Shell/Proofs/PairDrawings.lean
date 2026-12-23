/-
Drawings and maps at twin births and deaths whose waiting crossing is reached from outside.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.StandardTwin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.BigonDraws
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.FedEnd
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.PairData
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.ShadowMove
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Birth
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepOutside

/-!
# Drawings at births and deaths

If two families with one shadow make a parallel pair in a disc and both components run to the
waiting crossing through simple points from outside the disc, the drawings of the ends have the
maps of a twin birth, and those of the reversed move the maps of a twin death.

## Main definitions

* `KhovanovStudies.LasagnaBraid.IsWaitingEnd`: the runs to the waiting crossing.

## Main results

* `KhovanovStudies.LasagnaBraid.isTwinBirth_of_move`: **a birth.**
* `KhovanovStudies.LasagnaBraid.isTwinDeath_of_move`: **a death.**
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks FloerLinks.Sweep FurtherProofs.LasagnaBraid
open FloerLinks.Picture (toPlane)
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- From a point outside the disc the component `i` runs through simple points to the parameter
`μ`, forwards if `forth` and backwards otherwise. -/
def RunsIn (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (forth : Bool) (i : Fin n) (μ : ℝ) : Prop :=
  ∃ θ, (bif forth then θ < μ else μ < θ) ∧ vertProj (L i θ) ∉ Metric.closedBall c r ∧
    ∀ v ∈ uIcc θ μ, v ≠ μ → ¬ IsDouble L (L i v)

/-- Over `o` the component `hi` passes over `lo`, and both run there from outside the disc through
simple points. -/
def IsWaitingEnd (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (forth : Bool) (o : ℝ × ℝ) (hi lo : Fin n) : Prop :=
  ∃ μ ν, planeProj (L hi μ) = o ∧ planeProj (L lo ν) = o ∧ L lo ν 2 < L hi μ 2 ∧
    RunsIn L c r forth hi μ ∧ RunsIn L c r forth lo ν

/-- A crossing has one segment over. -/
theorem strand_over_unique {D : DrawnDiagram} {g : Fin D.numCrossings} {l l' : Bool}
    (h : D.strand (g, l) = D.overEdge g) (h' : D.strand (g, l') = D.overEdge g) : l = l' := by
  have hne : D.overEdge g ≠ D.underEdge g := fun e =>
    Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl g) (a₂ := .inr g) e)
  rcases D.strands g with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;> cases l' <;>
    simp_all [DrawnDiagram.strand, hne.symm]

variable {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : EuclideanSpace ℝ (Fin 2)}
  {r x y : ℝ} {hi lo : Fin n} {forth : Bool}

/-- **The pieces that feed the waiting crossing**: pieces outside the window, paired in both
drawings, that have the pigments of its ends. -/
theorem exists_feeding_pieces
    (hrest : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hAgree : AgreeOutside a.diagram b.diagram U m) (hχ : EqOn a.chart b.chart (interior U)ᶜ)
    (hrun : ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
      ∃ v, planeProj (Q x i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
        vertProj (Q x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q x) (Q x i u))
    {g : Fin b.diagram.numCrossings} {o : ℝ × ℝ}
    (hg : ∀ p, Placement.IsCrossPoint b.diagram g p → b.chart p = o)
    (hw : IsWaitingEnd (Q y) c r forth o hi lo) (l : Bool) :
    ∃ θ q q', IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj
        (Q x (if b.diagram.strand (g, l) = b.diagram.overEdge g then hi else lo) θ)) ∧
      IsOuterPair a.diagram b.diagram U q q' ∧ IsOuterPair b.diagram a.diagram U q' q ∧
      ∀ w : Coloured N b.diagram, pigments w q' = pigments w
        (bif forth then b.diagram.entryPiece (g, l) else b.diagram.exitPiece (g, l)) := by
  obtain ⟨μ, ν, hμ, hν, hlt, hrunμ, hrunν⟩ := hw
  have hd := isDouble_of_planeProj_eq (Q y) (hν.trans hμ.symm) fun hs =>
    hlt.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) (apply_eq_of_apply_eq _ hs))
  have hd' := isDouble_of_planeProj_eq (Q y) (hμ.trans hν.symm) fun hs =>
    hlt.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) (apply_eq_of_apply_eq _ hs).symm)
  have key : ∀ i κ, planeProj (Q y i κ) = o → IsDouble (Q y) (Q y i κ) →
      RunsIn (Q y) c r forth i κ → ∃ l' θ q q',
        IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q
          (planeProj (Q x i θ)) ∧
        IsOuterPair a.diagram b.diagram U q q' ∧ IsOuterPair b.diagram a.diagram U q' q ∧
        (b.diagram.strand (g, l') = b.diagram.overEdge g ↔
          ∀ j ξ, planeProj (Q y j ξ) = planeProj (Q y i κ) → Q y j ξ 2 ≤ Q y i κ 2) ∧
        ∀ w : Coloured N b.diagram, pigments w q' = pigments w
          (bif forth then b.diagram.entryPiece (g, l') else b.diagram.exitPiece (g, l')) := by
    rintro i κ hκ hκd ⟨θ, hside, hout, hfree⟩
    have hθκ : θ ≠ κ := by
      rintro rfl
      cases forth <;> exact lt_irrefl _ hside
    have e := hrest y right_mem_uIcc i θ (.inl hout)
    obtain ⟨q, q', hq, hq', hp⟩ := exists_outer_piece hrest hAgree hχ hrun (e ▸ hout)
      (fun h => hfree θ left_mem_uIcc hθκ (isDouble_of_agree (hrest y right_mem_uIcc) (e ▸ hout) h))
      (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) id
    obtain ⟨⟨g', l'⟩, hg', hover, hend⟩ := exists_crossing_end forth hside hκd hfree hq'
    obtain rfl : g' = g := by
      obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint g'
      obtain ⟨p', hp', -⟩ := Placement.exists_crossPoint g
      obtain rfl : p = p' := b.chart.injective
        ((hg' p hp).trans (hκ.trans (hg p' hp').symm))
      exact Placement.crossPoint_injective hp hp'
    obtain ⟨h₁, h₂, ht, hh, ho⟩ := id hp
    exact ⟨l', θ, q, q', hq, hp, ⟨h₂, h₁, ht.symm, hh.symm, by rwa [ht, hh]⟩, hover, hend⟩
  obtain ⟨l₁, θ₁, q₁, q₁', hq₁, hp₁, hp₁', hover₁, hend₁⟩ := key hi μ hμ hd' hrunμ
  obtain ⟨l₂, θ₂, q₂, q₂', hq₂, hp₂, hp₂', hover₂, hend₂⟩ := key lo ν hν hd hrunν
  have htop : b.diagram.strand (g, l₁) = b.diagram.overEdge g := hover₁.2 fun j ξ hjξ => by
    rcases DrawingCode.eq_or_eq_of_double b.draws.2.1 (mem_iUnion.2 ⟨hi, μ, rfl⟩)
      (mem_iUnion.2 ⟨lo, ν, rfl⟩) (mem_iUnion.2 ⟨j, ξ, rfl⟩) (fun e => hlt.ne (by rw [e]))
      (hμ.trans hν.symm) hjξ.symm with e | e <;> rw [e]
    exact hlt.le
  by_cases hl : b.diagram.strand (g, l) = b.diagram.overEdge g
  · obtain rfl := strand_over_unique hl htop
    exact ⟨θ₁, q₁, q₁', by rw [if_pos hl]; exact hq₁, hp₁, hp₁', hend₁⟩
  · obtain rfl : l = l₂ := by
      have h₂ : b.diagram.strand (g, l₂) ≠ b.diagram.overEdge g := fun e =>
        (hover₂.1 e hi μ (hμ.trans hν.symm)).not_gt hlt
      cases l <;> cases l₂ <;> cases l₁ <;> first | rfl | contradiction
    exact ⟨θ₂, q₂, q₂', by rw [if_neg hl]; exact hq₂, hp₂, hp₂', hend₂⟩

variable {M : Fin 2 → Fin n × ℝ}

set_option maxHeartbeats 1000000 in
-- the drawings of both twins carry large types to unify
/-- **The drawings of a move that makes a waiting pair**, with the maps of the move and the pieces
that feed the waiting crossing. -/
theorem exists_pairDrawings
    (hrestQ : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    (hrestR : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (R u i θ) ∉ Metric.closedBall c r ∨
      vertProj (R x i θ) ∉ Metric.closedBall c r) → R u i θ = R x i θ)
    (hshadow : ∀ i θ, planeProj (R x i θ) = planeProj (Q x i θ))
    (hsame : ∀ i u j v, planeProj (Q x i u) = planeProj (Q x j v) →
      Q x i u 2 < Q x j v 2 → R x i u 2 < R x j v 2)
    (hQpair : MakesParallelPair (Q x) (Q y) c r) (hRmove : IsPairMove (R x) (R y) c r)
    (ht : IsTwinAt (Q y) (R y) M) (hin : ∀ e, vertProj (Q y (M e).1 (M e).2) ∈ Metric.ball c r)
    (hw : IsWaitingEnd (Q y) c r forth (planeProj (Q y (M 1).1 (M 1).2)) hi lo) :
    ∃ (a : SameLink.Drawing (Q x)) (ha : Draws a.diagram (R x) a.chart)
      (b : SameLink.Drawing (Q y)) (p q : Fin b.diagram.numCrossings)
      (hb : IsTwinDrawing b (R y) M p q) (U : Set (ℝ × ℝ)),
      b.diagram.numCrossings = a.diagram.numCrossings + 2 ∧
      a.diagram.numCrossings ≤ (p : ℕ) ∧ a.diagram.numCrossings ≤ (q : ℕ) ∧ p ≠ q ∧
      EqOn a.chart b.chart (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ a.chart '' U ∧ roundDisc (toPlane c) r ⊆ b.chart '' U ∧
      (∀ i : Fin n, ∃ θ o o', IsPiecePlace a
          (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) o (planeProj (Q x i θ)) ∧
        IsPiecePlace b (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) o'
          (planeProj (Q y i θ)) ∧
        IsOuterPair a.diagram b.diagram U o o' ∧ IsOuterPair b.diagram a.diagram U o' o) ∧
      (∀ i : Fin n, ∃ θ o o', IsPiecePlace (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ :
          SameLink.Drawing (R x)) (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) o
            (planeProj (R x i θ)) ∧
        IsPiecePlace (switchedDrawing b {p, q} hb.2.2)
          (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) o' (planeProj (R y i θ)) ∧
        IsOuterPair a.diagram (switchAt b.diagram {p, q}) U o o' ∧
        IsOuterPair (switchAt b.diagram {p, q}) a.diagram U o' o) ∧
      (∀ l : Bool, ∃ θ o o', IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) o
          (planeProj (Q x (if b.diagram.strand (q, l) = b.diagram.overEdge q then hi else lo) θ)) ∧
        IsOuterPair a.diagram b.diagram U o o' ∧ IsOuterPair b.diagram a.diagram U o' o ∧
        ∀ w : Coloured N b.diagram, pigments w o' = pigments w
          (bif forth then b.diagram.entryPiece (q, l) else b.diagram.exitPiece (q, l))) ∧
      ∃ (f : GradedChainMap N a.diagram b.diagram 0) (f' : GradedChainMap N b.diagram a.diagram 0)
        (g : GradedChainMap N a.diagram (switchAt b.diagram {p, q}) 0)
        (g' : GradedChainMap N (switchAt b.diagram {p, q}) a.diagram 0),
        IsTwinMove p q f f' g g' ∧ IsReidemeisterMap U f ∧ IsReidemeisterMap U f' ∧
          IsReidemeisterMap U g ∧ IsReidemeisterMap U g' := by
  obtain ⟨P, I, lo', hi', hPx, hPy, hA, hpar⟩ := hQpair
  obtain ⟨P', I', lo'', hi'', hPx', -, hA'⟩ := hRmove
  obtain ⟨a, b, A, pos, m, hag, hin₀, hin₁, rfl, hnb, hχ, hcov, hexit⟩ :=
    exists_bigonDraws (L := ![Q x, Q y]) (Fin.forall_fin_two.2 ⟨hPx, hPy⟩) hA hpar
  set U := A.map '' StandardBigon.disc
  obtain ⟨-, hrun⟩ := outer_runs hPx hexit
  obtain ⟨p, hp⟩ := exists_crossing_of_isDouble b (ht.double 0)
  obtain ⟨q, hq⟩ := exists_crossing_of_isDouble b (ht.double 1)
  have hne : p ≠ q := crossing_ne_of_places hp hq ht.ne
  have hle : ∀ {g : Fin b.diagram.numCrossings} {e : Fin 2},
      (∀ v, Placement.IsCrossPoint b.diagram g v →
        b.chart v = planeProj (Q y (M e).1 (M e).2)) → a.diagram.numCrossings ≤ (g : ℕ) :=
    fun {g e} hg =>
      let ⟨v, hv, _⟩ := Placement.exists_crossPoint g
      le_of_mem_ball hag.2.2.2.2.2.2.1 hcov hv (hin e) (hg v hv)
  have hb : IsTwinDrawing b (R y) M p q := isTwinDrawing_of_places ht hp hq
  have ha : Draws a.diagram (R x) a.chart := draws_of_sameOrder hshadow hsame a.draws
  have hv : ∀ i θ, vertProj (R x i θ) = vertProj (Q x i θ) := fun i θ =>
    Sweep.vertProj_eq_iff.2 (hshadow i θ)
  have hag' : AgreeOutside a.diagram (switchAt b.diagram {p, q}) U a.diagram.numCrossings := by
    have := agreeOutside_switchAt hag (P := (∅ : Finset (Fin a.diagram.numCrossings)))
      (P' := {p, q}) fun u v huv hlt => iff_of_false (Finset.notMem_empty u) fun hv => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        have h₁ := hle hp
        have h₂ := hle hq
        rcases hv with rfl | rfl <;> omega
    rwa [switchAt_empty] at this
  exact ⟨a, ha, b, p, q, hb, U, hnb, hle hp, hle hq, hne, hχ,
    image_eq_of_eqOn_compl hχ ▸ hcov, hcov,
    exists_outer_pieces hPx hA hrestQ hag hχ hrun,
    exists_outer_pieces (a := (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ :
        SameLink.Drawing (R x))) (b := switchedDrawing b {p, q} hb.2.2) hPx' hA' hrestR hag' hχ
      fun i s ho hd =>
        let ⟨v, hv', huv⟩ := hrun i s (hv i s ▸ ho) fun h => hd (isDouble_of_shadow hshadow h)
        ⟨v, hshadow i v ▸ hv', fun u hu => ⟨hv i u ▸ (huv u hu).1, fun h =>
          (huv u hu).2 (isDouble_of_shadow (fun i θ => (hshadow i θ).symm) h)⟩⟩,
    exists_feeding_pieces hrestQ hag hχ hrun hq hw,
    exists_isTwinMove N A pos hag hin₀ hin₁ hne (hle hp) (hle hq)⟩

variable {s t : ℝ} {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

set_option maxHeartbeats 1000000 in
-- the drawings of both twins carry large types to unify
/-- **A twin birth** where the first family makes a parallel pair with a waiting crossing. -/
theorem isTwinBirth_of_move (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    (hs : Q s = L) (ht' : Q t = L') (hs' : R s = K) (ht'' : R t = K')
    (hgenQ : ∃ t₀, ∀ u ∈ uIcc s t, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u))
    (hgenR : ∃ t₀, ∀ u ∈ uIcc s t, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (R u))
    (hrestQ : ∀ u ∈ uIcc s t, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q s i θ) ∉ Metric.closedBall c r) → Q u i θ = Q s i θ)
    (hrestR : ∀ u ∈ uIcc s t, ∀ i θ, (vertProj (R u i θ) ∉ Metric.closedBall c r ∨
      vertProj (R s i θ) ∉ Metric.closedBall c r) → R u i θ = R s i θ)
    (hshadow : ∀ i θ, planeProj (R s i θ) = planeProj (Q s i θ))
    (hsame : ∀ i u j v, planeProj (Q s i u) = planeProj (Q s j v) →
      Q s i u 2 < Q s j v 2 → R s i u 2 < R s j v 2)
    (hQpair : MakesParallelPair (Q s) (Q t) c r) (hRmove : IsPairMove (R s) (R t) c r)
    (ht : IsTwinAt (Q t) (R t) M) (hin : ∀ e, vertProj (Q t (M e).1 (M e).2) ∈ Metric.ball c r)
    (hw : IsWaitingEnd (Q t) c r forth (planeProj (Q t (M 1).1 (M 1).2)) hi lo) :
    IsTwinBirth N k (Link.Isotopy.alongTo hQ hs ht') (Link.Isotopy.alongTo hR hs' ht'') M hi lo
      forth := by
  subst hs ht' hs' ht''
  obtain ⟨a, ha, b, p, q, hb, U, hnb, hp, hq, hne, hχ, hcov, -, hoQ, hoR, hfed, F, F', G, G',
      htwins, hF, -, hG, -⟩ := exists_pairDrawings (N := N) hrestQ hrestR hshadow hsame hQpair hRmove ht hin hw
  obtain ⟨hF₁, hF₂, hF₃, hF₄⟩ := move_facts (k := k) hN hQ hgenQ hQpair.isPairMove hrestQ
    (.inl ⟨rfl, hnb⟩) hχ hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, h₃, _⟩ := hoQ i; ⟨θ, o, o', h₁, h₂, h₃⟩) hF
  obtain ⟨hG₁, hG₂, hG₃, hG₄⟩ := move_facts (k := k) hN hR hgenR hRmove hrestR
    (a := ⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩)
    (b := switchedDrawing b {p, q} hb.2.2) (.inl ⟨rfl, hnb⟩) hχ hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, h₃, _⟩ := hoR i; ⟨θ, o, o', h₁, h₂, h₃⟩) hG
  refine ⟨a, ha, b, p, q, hb, U, F, G,
    ⟨hnb, hp, hq, hne, hF, hG, hF₁, hG₁, hF₂, hG₂, hF₃, hG₃, fun l => ?_, hshadow, F', G', htwins⟩,
    hF₄, hG₄⟩
  obtain ⟨hA, tf, hl, -⟩ := hF₁
  obtain ⟨θ, o, o', ho, hpair, -, hend⟩ := hfed l
  exact ⟨θ, o, ho, fun u w hne' =>
    (pigments_eq_of_componentEntries_ne_zero hA hl hne' hpair).trans (hend w)⟩

set_option maxHeartbeats 1000000 in
-- the drawings of both twins carry large types to unify
/-- **A twin death** where the first family removes a parallel pair with a waiting crossing. -/
theorem isTwinDeath_of_move (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    (hs : Q s = L) (ht' : Q t = L') (hs' : R s = K) (ht'' : R t = K')
    (hgenQ : ∃ t₀, ∀ u ∈ uIcc s t, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u))
    (hgenR : ∃ t₀, ∀ u ∈ uIcc s t, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (R u))
    (hrestQ : ∀ u ∈ uIcc s t, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q s i θ) ∉ Metric.closedBall c r) → Q u i θ = Q s i θ)
    (hrestR : ∀ u ∈ uIcc s t, ∀ i θ, (vertProj (R u i θ) ∉ Metric.closedBall c r ∨
      vertProj (R s i θ) ∉ Metric.closedBall c r) → R u i θ = R s i θ)
    (hshadow : ∀ i θ, planeProj (R t i θ) = planeProj (Q t i θ))
    (hsame : ∀ i u j v, planeProj (Q t i u) = planeProj (Q t j v) →
      Q t i u 2 < Q t j v 2 → R t i u 2 < R t j v 2)
    (hQpair : MakesParallelPair (Q t) (Q s) c r) (hRmove : IsPairMove (R s) (R t) c r)
    (hM : IsTwinAt (Q s) (R s) M) (hin : ∀ e, vertProj (Q s (M e).1 (M e).2) ∈ Metric.ball c r)
    (hw : IsWaitingEnd (Q s) c r forth (planeProj (Q s (M 1).1 (M 1).2)) hi lo) :
    IsTwinDeath N k (Link.Isotopy.alongTo hQ hs ht') (Link.Isotopy.alongTo hR hs' ht'') M hi lo
      forth := by
  subst hs ht' hs' ht''
  obtain ⟨b, hb, a, p, q, ha, U, hna, hp, hq, hne, hχ, -, hcov, hoQ, hoR, hfed, F', F, G', G,
      htwins, -, hF, -, hG⟩ := exists_pairDrawings (N := N) (rests_symm hrestQ) (rests_symm hrestR)
        hshadow hsame hQpair hRmove.symm hM hin hw
  obtain ⟨hF₁, hF₂, hF₃, hF₄⟩ := move_facts (k := k) hN hQ hgenQ hQpair.isPairMove.symm hrestQ
    (.inr ⟨hna, rfl⟩) hχ.symm hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, _, h₃⟩ := hoQ i; ⟨θ, o', o, h₂, h₁, h₃⟩) hF
  obtain ⟨hG₁, hG₂, hG₃, hG₄⟩ := move_facts (k := k) hN hR hgenR hRmove hrestR
    (a := switchedDrawing a {p, q} ha.2.2)
    (b := ⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩) (.inr ⟨hna, rfl⟩) hχ.symm hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, _, h₃⟩ := hoR i; ⟨θ, o', o, h₂, h₁, h₃⟩) hG
  refine ⟨a, p, q, ha, b, hb, U, F, G,
    ⟨hna, hp, hq, hne, hF, hG, hF₁, hG₁, hF₂, hG₂, hF₃, hG₃, fun l => ?_, hshadow, F', G', htwins⟩,
    hF₄, hG₄⟩
  obtain ⟨hA, tf, hl, -⟩ := hF₁
  obtain ⟨θ, o, o', ho, -, hpair, hend⟩ := hfed l
  exact ⟨θ, o, ho, fun v w hne' =>
    (pigments_eq_of_componentEntries_ne_zero hA hl hne' hpair).symm.trans (hend w)⟩

end KhovanovStudies.LasagnaBraid

end
