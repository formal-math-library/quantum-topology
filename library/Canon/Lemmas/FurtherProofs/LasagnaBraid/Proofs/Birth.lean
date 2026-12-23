/-
Twin maps at the birth and at the death of a parallel pair of crossings.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.PairMove
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.CarriesDots
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinMove
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Draws

/-!
# Births and deaths of twin pairs

Two families of links with one shadow are one second move in a disc, the new crossings those of
two strands that run alike, and agree in height order except at these crossings.  Then the ends
have one pair of drawings with maps of the move to the diagram and to the switched diagram: both
are tangle maps of power zero that carry the dots and are the maps of the two movies.

## Main definitions

* `FurtherProofs.LasagnaBraid.IsPairMove`, `MakesParallelPair`: the moves.

## Main results

* `FurtherProofs.LasagnaBraid.exists_twinBirth`: **a birth.**
* `FurtherProofs.LasagnaBraid.exists_twinDeath`: **a death.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj SameParam)
open FloerLinks FloerLinks.Sweep
open FloerLinks.Picture (toPlane)
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The links differ by a move of two arcs in the disc. -/
def IsPairMove (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : Prop :=
  ∃ (P : Fin 2 → PlaneDiagram n) (I : Fin 2 → Fin n) (lo hi : Fin 2 → ℝ),
    (P 0).IsProjectionOf L ∧ (P 1).IsProjectionOf L' ∧ MoveStep.IsMoveArcs P c r I lo hi

/-- The second link has a parallel pair of crossings made by a second move in the disc. -/
def MakesParallelPair (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (P : Fin 2 → PlaneDiagram n) (I : Fin 2 → Fin n) (lo hi : Fin 2 → ℝ),
    (P 0).IsProjectionOf L ∧ (P 1).IsProjectionOf L' ∧ MoveStep.IsMoveArcs P c r I lo hi ∧
      IsParallelPair (P 1) c r

/-- A pair made by parallel strands is made by a move of two arcs. -/
theorem MakesParallelPair.isPairMove (h : MakesParallelPair L L' c r) : IsPairMove L L' c r := by
  obtain ⟨P, I, lo, hi, h₀, h₁, hA, -⟩ := h
  exact ⟨P, I, lo, hi, h₀, h₁, hA⟩

/-- A move of two arcs may be run backwards. -/
theorem IsPairMove.symm (h : IsPairMove L L' c r) : IsPairMove L' L c r := by
  obtain ⟨P, I, lo, hi, h₀, h₁, hA⟩ := h
  exact ⟨![P 1, P 0], I, lo, hi, h₁, h₀, hA.swap (by norm_num)⟩

/-- Links with one shadow have the same double points. -/
theorem isDouble_of_shadow (hsh : ∀ i u, planeProj (K i u) = planeProj (L i u)) {i : Fin n}
    {u : ℝ} (h : IsDouble L (L i u)) : IsDouble K (K i u) := by
  obtain ⟨-, z, hz, hne, hzu⟩ := h
  obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hz
  exact ⟨mem_iUnion.2 ⟨i, u, rfl⟩, K j v, mem_iUnion.2 ⟨j, v, rfl⟩,
    fun e => hne (apply_eq_of_apply_eq L (K.injective e)),
    by rw [hsh, hsh]; exact hzu⟩

/-- Each component has a simple point outside the disc of a move. -/
theorem exists_outer_simple {P : Fin 2 → PlaneDiagram n} {a : ℕ} {I : Fin a → Fin n}
    {lo hi : Fin a → ℝ} (hA : MoveStep.IsMoveArcs P c r I lo hi) (hP : (P 0).IsProjectionOf L)
    (i : Fin n) :
    ∃ θ, vertProj (L i θ) ∉ Metric.closedBall c r ∧ ¬ IsDouble L (L i θ) := by
  by_cases hi' : ∃ q, I q = i
  · obtain ⟨q, rfl⟩ := hi'
    obtain ⟨δ, hδ, hout, -, -⟩ := hA.pair.exists_side q
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (MoveStep.isOpen_isSimpleAt P (I q)) (lo q)
      (hA.pair.lo_simple q)
    refine ⟨lo q - min δ (ε / 2), fun hin => ?_, not_isDouble_of_isSimpleAt hP (hball ?_)⟩
    · refine hout (lo q - min δ (ε / 2)) ⟨by linarith [min_le_left δ (ε / 2)],
        by linarith [lt_min hδ (half_pos hε)]⟩ ((hA.pair.closed_iff 0 _ _).1 ?_)
      rw [hP.1]
      exact Metric.mem_closedBall.1 hin
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right δ (ε / 2), lt_min hδ (half_pos hε)]
  · have hinf : (Ico (0 : ℝ) (2 * Real.pi)).Infinite := Ico_infinite Real.two_pi_pos
    obtain ⟨θ, hθ, hnot⟩ := hinf.exists_notMem_finite
      ((P 0).finite_crossingParams.preimage (Prod.mk_right_injective i).injOn)
    refine ⟨θ, fun hin => ?_, fun hd => hnot ⟨hθ, ?_⟩⟩
    · obtain ⟨q, hq⟩ := (hA.pair.closed_iff 0 i θ).1
        (Metric.mem_closedBall.1 (by rw [hP.1]; exact hin))
      exact hi' ⟨q, hq.1.symm⟩
    · obtain ⟨-, z, hz, hne, hzu⟩ := hd
      obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hz
      refine ⟨j, v, by rw [hP.1, hP.1]; exact (Sweep.vertProj_eq_iff.2 hzu).symm, fun hs => hne ?_⟩
      exact (apply_eq_of_apply_eq L hs).symm

/-- A map of a move with two crossings more on one side is a tangle map with all other crossings
outside. -/
theorem isTangleMap_of_isReidemeisterMap {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}
    {f : GradedChainMap N D D' 0} (hf : IsReidemeisterMap U f)
    (hnum : D.numCrossings = m ∧ D'.numCrossings = m + 2 ∨
      D.numCrossings = m + 2 ∧ D'.numCrossings = m) : TangleMaps.IsTangleMap U m f := by
  obtain ⟨j, a, κ, κ', g, tf, tg, hA, hkind, hS, hS', hl, -, -, ht, -⟩ := hf.exists_pieces
  obtain rfl : j = m := by
    have h₁ := hS.1
    have h₂ := hS'.1
    rcases hkind with h | h | h | h | h <;> obtain ⟨-, rfl, rfl⟩ := h <;> omega
  exact ⟨hA, tf, hl, fun E E' m' hA' hs hs' =>
    let ⟨F, _, hF, _⟩ := ht E E' m' hA' hs hs'
    ⟨F, hF⟩⟩

variable {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y : ℝ}

/-- Between drawings of the ends of a move, agreeing outside a window with the way out, each
component has an outer pair of pieces at one parameter. -/
theorem exists_outer_pieces {P : Fin 2 → PlaneDiagram n} {I : Fin 2 → Fin n} {lo hi : Fin 2 → ℝ}
    (hPx : (P 0).IsProjectionOf (Q x)) (hA : MoveStep.IsMoveArcs P c r I lo hi)
    (hdisc : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hAgree : AgreeOutside a.diagram b.diagram U m) (hχ : EqOn a.chart b.chart (interior U)ᶜ)
    (hrun : ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
      ∃ v, planeProj (Q x i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
        vertProj (Q x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q x) (Q x i u)) (i : Fin n) :
    ∃ θ q q', IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q
        (planeProj (Q x i θ)) ∧
      IsPiecePlace b (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) q'
        (planeProj (Q y i θ)) ∧
      IsOuterPair a.diagram b.diagram U q q' ∧ IsOuterPair b.diagram a.diagram U q' q := by
  obtain ⟨θ, hout, hnd⟩ := exists_outer_simple hA hPx i
  obtain ⟨q, q', hq, hq', hp⟩ :=
    exists_outer_piece hdisc hAgree hχ hrun hout hnd Fin.elim0 Fin.elim0
  obtain ⟨h₁, h₂, ht, hh, ho⟩ := id hp
  exact ⟨θ, q, q', hq, hq', hp, h₂, h₁, ht.symm, hh.symm, by rwa [ht, hh]⟩

/-- **The map of a move between such drawings**: a tangle map of power zero that carries the dots
and is the map of the movie. -/
theorem move_facts (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q)
    (hgen : ∃ t₀, ∀ u ∈ uIcc x y, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u))
    (hmove : IsPairMove (Q x) (Q y) c r)
    (hdisc : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hnum : a.diagram.numCrossings = m ∧ b.diagram.numCrossings = m + 2 ∨
      a.diagram.numCrossings = m + 2 ∧ b.diagram.numCrossings = m)
    (hχ : EqOn a.chart b.chart (interior U)ᶜ) (hcov : roundDisc (toPlane c) r ⊆ a.chart '' U)
    (houter : ∀ i : Fin n, ∃ θ q q', IsPiecePlace a
        (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (Q x i θ)) ∧
      IsPiecePlace b (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) q'
        (planeProj (Q y i θ)) ∧
      IsOuterPair a.diagram b.diagram U q q')
    {f : GradedChainMap N a.diagram b.diagram 0} (hf : IsReidemeisterMap U f) :
    TangleMaps.IsTangleMap U m f ∧ LocalMaps.IsPowerNormal 0 f ∧ CarriesDots N a b f ∧
      ∀ S : LinkCobordism (Q x) (Q y),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S (f.homologyMap k) := by
  obtain ⟨t₀, hgen⟩ := hgen
  obtain ⟨P, I, lo, hi, hPx, hPy, hA⟩ := hmove
  have hT := isTangleMap_of_isReidemeisterMap hf hnum
  refine ⟨hT, LocalMaps.isPowerNormal_of_isReidemeisterMap hN hf,
    carriesDots_of_forall_exists fun i => ?_,
    isMovieMap_of_move hQ hgen hPx hPy hA hdisc hf hχ hcov⟩
  obtain ⟨θ, q, q', hq, hq', hp⟩ := houter i
  exact ⟨θ, θ, q, q', hq, hq', isCarried_of_isTangleMap hT (fun e => e.elim0)
    fun _ => ⟨q, q', .refl _, hp, .refl _⟩⟩

/-- The drawing of the link with crossings, switched at the pair, draws the twin. -/
theorem isTwinDrawing_of_places {b : SameLink.Drawing L} {M : Fin 2 → Fin n × ℝ}
    (ht : IsTwinAt L K M) {p q : Fin b.diagram.numCrossings}
    (hp : ∀ v, Placement.IsCrossPoint b.diagram p v →
      b.chart v = planeProj (L (M 0).1 (M 0).2))
    (hq : ∀ v, Placement.IsCrossPoint b.diagram q v →
      b.chart v = planeProj (L (M 1).1 (M 1).2)) : IsTwinDrawing b K M p q := by
  refine ⟨hp, hq, draws_switchAt b.draws ht.shadow fun e v i u j w hev hi hj hlt => ?_⟩
  refine (ht.reversed i u j w (hi.trans hj.symm) hlt).trans ?_
  rw [Finset.mem_insert, Finset.mem_singleton]
  have key : ∀ {g : Fin b.diagram.numCrossings} {o : ℝ × ℝ},
      (∀ v, Placement.IsCrossPoint b.diagram g v → b.chart v = o) →
        (b.chart v = o ↔ e = g) := fun {g o} hg => by
    refine ⟨fun ho => ?_, fun he => hg v (he ▸ hev)⟩
    obtain ⟨v', hv', -⟩ := Placement.exists_crossPoint g
    obtain rfl : v' = v := b.chart.injective ((hg v' hv').trans ho.symm)
    exact Placement.crossPoint_injective hev hv'
  rw [hi, Fin.exists_fin_two, key hp, key hq]

variable {R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M : Fin 2 → Fin n × ℝ}

/-- The common drawings of a pair move of twins, with maps forwards and backwards. -/
theorem exists_twinMoveDrawings
    (hrestQ : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    (hrestR : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (R u i θ) ∉ Metric.closedBall c r ∨
      vertProj (R x i θ) ∉ Metric.closedBall c r) → R u i θ = R x i θ)
    (hshadow : ∀ i θ, planeProj (R x i θ) = planeProj (Q x i θ))
    (hsame : ∀ i u j v, planeProj (Q x i u) = planeProj (Q x j v) →
      Q x i u 2 < Q x j v 2 → R x i u 2 < R x j v 2)
    (hpair : MakesParallelPair (Q x) (Q y) c r) (ht : IsTwinAt (Q y) (R y) M)
    (hin : ∀ e, vertProj (Q y (M e).1 (M e).2) ∈ Metric.ball c r) :
    ∃ (a : SameLink.Drawing (Q x)) (ha : Draws a.diagram (R x) a.chart)
      (b : SameLink.Drawing (Q y)) (p q : Fin b.diagram.numCrossings)
      (hb : IsTwinDrawing b (R y) M p q) (U : Set (ℝ × ℝ)) (m : ℕ),
      a.diagram.numCrossings = m ∧ b.diagram.numCrossings = m + 2 ∧
      m ≤ (p : ℕ) ∧ m ≤ (q : ℕ) ∧ p ≠ q ∧ EqOn a.chart b.chart (interior U)ᶜ ∧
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
      (∃ f : GradedChainMap N a.diagram b.diagram 0, IsReidemeisterMap U f) ∧
      ∃ g : GradedChainMap N a.diagram (switchAt b.diagram {p, q}) 0, IsReidemeisterMap U g := by
  obtain ⟨P, I, lo, hi, hPx, hPy, hA, hpar⟩ := hpair
  obtain ⟨a, b, U, m, hag, hna, hnb, hχ, hcov, hexit, hf, hg⟩ :=
    exists_twinDraws N (L := ![Q x, Q y]) (Fin.forall_fin_two.2 ⟨hPx, hPy⟩) hA hpar
  obtain ⟨hdbl, hrun⟩ := outer_runs hPx hexit
  have hfit : FitsDisc b.diagram U m := hag.2.2.2.2.2.2.1
  obtain ⟨p, hp⟩ := exists_crossing_of_isDouble b (ht.double 0)
  obtain ⟨q, hq⟩ := exists_crossing_of_isDouble b (ht.double 1)
  have hne : p ≠ q := crossing_ne_of_places hp hq ht.ne
  have hle : ∀ {g : Fin b.diagram.numCrossings} {e : Fin 2},
      (∀ v, Placement.IsCrossPoint b.diagram g v →
        b.chart v = planeProj (Q y (M e).1 (M e).2)) → m ≤ (g : ℕ) := fun {g e} hg => by
    obtain ⟨v, hv, -⟩ := Placement.exists_crossPoint g
    exact le_of_mem_ball hfit hcov hv (hin e) (hg v hv)
  rw [innerCrossings_eq_pair hnb (hle hp) (hle hq) hne] at hg
  have ha : Draws a.diagram (R x) a.chart := by
    have := draws_switchAt a.draws hshadow (P := ∅) fun e v i u j w _ hi hj hlt =>
      iff_of_false (hsame i u j w (hi.trans hj.symm) hlt).not_gt (Finset.notMem_empty e)
    rwa [switchAt_empty] at this
  have hb : IsTwinDrawing b (R y) M p q := isTwinDrawing_of_places ht hp hq
  have hcova : roundDisc (toPlane c) r ⊆ a.chart '' U := image_eq_of_eqOn_compl hχ ▸ hcov
  obtain ⟨PR, hPR⟩ := exists_isProjectionOf_of_shadow hPx hshadow
  have hvert : ∀ i θ, vertProj (R x i θ) = vertProj (Q x i θ) := fun i θ =>
    (Sweep.vertProj_eq_iff).2 (hshadow i θ)
  have hrunR : ∀ i s, vertProj (R x i s) ∉ Metric.closedBall c r →
      ¬ IsDouble (R x) (R x i s) →
      ∃ v, planeProj (R x i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
        vertProj (R x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (R x) (R x i u) :=
      fun i s ho hd => by
    obtain ⟨v, hv, huv⟩ := hrun i s (hvert i s ▸ ho) fun h =>
      hd (isDouble_of_shadow hshadow h)
    exact ⟨v, hshadow i v ▸ hv, fun u hu => ⟨hvert i u ▸ (huv u hu).1,
      fun h => (huv u hu).2 (isDouble_of_shadow (fun i θ => (hshadow i θ).symm) h)⟩⟩
  have houtR : ∀ i : Fin n, ∃ θ o o', IsPiecePlace (⟨a.diagram, a.chart, a.uncoloured, a.apart,
      ha⟩ : SameLink.Drawing (R x)) (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) o
        (planeProj (R x i θ)) ∧
      IsPiecePlace (switchedDrawing b {p, q} hb.2.2)
        (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) o' (planeProj (R y i θ)) ∧
      IsOuterPair a.diagram (switchAt b.diagram {p, q}) U o o' ∧
      IsOuterPair (switchAt b.diagram {p, q}) a.diagram U o' o := fun i => by
    obtain ⟨θ, hout, hnd⟩ := exists_outer_simple hA hPx i
    have hag' : AgreeOutside a.diagram (switchAt b.diagram {p, q}) U m := by
      have := agreeOutside_switchAt hag (P := (∅ : Finset (Fin a.diagram.numCrossings)))
        (P' := {p, q}) fun u v huv hlt => iff_of_false (Finset.notMem_empty u) fun hv => by
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact absurd (hle hp) (by omega)
          · rw [Finset.mem_singleton] at hv
            subst hv
            exact absurd (hle hq) (by omega)
      rwa [switchAt_empty] at this
    obtain ⟨o, o', ho, ho', hpr⟩ := exists_outer_piece
      (a := (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing (R x)))
      (b := switchedDrawing b {p, q} hb.2.2) hrestR hag' hχ hrunR (hvert i θ ▸ hout)
      (fun h => hnd (isDouble_of_shadow (fun i θ => (hshadow i θ).symm) h))
      Fin.elim0 Fin.elim0
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := id hpr
    exact ⟨θ, o, o', ho, ho', hpr, h₂, h₁, h₃.symm, h₄.symm, by rwa [h₃, h₄]⟩
  exact ⟨a, ha, b, p, q, hb, U, m, hna, hnb, hle hp, hle hq, hne, hχ, hcova, hcov,
    exists_outer_pieces hPx hA hrestQ hag hχ hrun, houtR, hf, hg⟩

variable {s t : ℝ}

set_option maxHeartbeats 1000000 in
-- the drawings of both twins carry large types to unify
/-- **A birth of a parallel pair of twins**: drawings of the ends with twin maps. -/
theorem exists_twinBirth (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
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
    (ht : IsTwinAt (Q t) (R t) M)
    (hin : ∀ e, vertProj (Q t (M e).1 (M e).2) ∈ Metric.ball c r) :
    ∃ (a : SameLink.Drawing (Q s)) (ha : Draws a.diagram (R s) a.chart)
      (b : SameLink.Drawing (Q t)) (x y : Fin b.diagram.numCrossings)
      (hb : IsTwinDrawing b (R t) M x y) (U : Set (ℝ × ℝ))
      (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0),
      b.diagram.numCrossings = a.diagram.numCrossings + 2 ∧
      a.diagram.numCrossings ≤ (x : ℕ) ∧ a.diagram.numCrossings ≤ (y : ℕ) ∧ x ≠ y ∧
      TangleMaps.IsTangleMap U a.diagram.numCrossings F ∧
      TangleMaps.IsTangleMap U a.diagram.numCrossings G ∧
      LocalMaps.IsPowerNormal 0 F ∧ LocalMaps.IsPowerNormal 0 G ∧
      CarriesDots N a b F ∧
      CarriesDots N (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing (R s))
        (switchedDrawing b {x, y} hb.2.2) G ∧
      (∀ S : LinkCobordism (Q s) (Q t),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism (R s) (R t),
        S.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) →
          IsMovieMap N k (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha).toDrawnLink
            (switchedDrawing b {x, y} hb.2.2).toDrawnLink S (G.homologyMap k) := by
  obtain ⟨a, ha, b, p, q, hb, U, m, rfl, hnb, hp, hq, hne, hχ, hcov, -, hoQ, hoR, ⟨F, hF⟩,
      G, hG⟩ := exists_twinMoveDrawings hrestQ hrestR hshadow hsame hQpair ht hin
  obtain ⟨hF₁, hF₂, hF₃, hF₄⟩ := move_facts (k := k) hN hQ hgenQ hQpair.isPairMove hrestQ
    (.inl ⟨rfl, hnb⟩) hχ hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, h₃, _⟩ := hoQ i; ⟨θ, o, o', h₁, h₂, h₃⟩) hF
  obtain ⟨hG₁, hG₂, hG₃, hG₄⟩ := move_facts (k := k) hN hR hgenR hRmove hrestR
    (a := ⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩)
    (b := switchedDrawing b {p, q} hb.2.2) (.inl ⟨rfl, hnb⟩) hχ hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, h₃, _⟩ := hoR i; ⟨θ, o, o', h₁, h₂, h₃⟩) hG
  exact ⟨a, ha, b, p, q, hb, U, F, G, hnb, hp, hq, hne, hF₁, hG₁, hF₂, hG₂, hF₃, hG₃, hF₄,
    hG₄⟩

/-- The rest outside a disc seen from the other end. -/
theorem rests_symm (h : ∀ u ∈ uIcc s t, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q s i θ) ∉ Metric.closedBall c r) → Q u i θ = Q s i θ) :
    ∀ u ∈ uIcc t s, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q t i θ) ∉ Metric.closedBall c r) → Q u i θ = Q t i θ := by
  intro u hu i θ hout
  rw [uIcc_comm] at hu
  rcases hout with ho | ho
  · have e := h u hu i θ (.inl ho)
    exact e.trans (h t right_mem_uIcc i θ (.inr (e ▸ ho))).symm
  · have e := h t right_mem_uIcc i θ (.inl ho)
    exact (h u hu i θ (.inr (e ▸ ho))).trans e.symm

set_option maxHeartbeats 1000000 in
-- the drawings of both twins carry large types to unify
/-- **A death of a parallel pair of twins**: drawings of the ends with twin maps. -/
theorem exists_twinDeath (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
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
    (hs : IsTwinAt (Q s) (R s) M)
    (hin : ∀ e, vertProj (Q s (M e).1 (M e).2) ∈ Metric.ball c r) :
    ∃ (a : SameLink.Drawing (Q s)) (x y : Fin a.diagram.numCrossings)
      (ha : IsTwinDrawing a (R s) M x y) (b : SameLink.Drawing (Q t))
      (hb : Draws b.diagram (R t) b.chart) (U : Set (ℝ × ℝ))
      (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N (switchAt a.diagram {x, y}) b.diagram 0),
      a.diagram.numCrossings = b.diagram.numCrossings + 2 ∧
      b.diagram.numCrossings ≤ (x : ℕ) ∧ b.diagram.numCrossings ≤ (y : ℕ) ∧ x ≠ y ∧
      TangleMaps.IsTangleMap U b.diagram.numCrossings F ∧
      TangleMaps.IsTangleMap U b.diagram.numCrossings G ∧
      LocalMaps.IsPowerNormal 0 F ∧ LocalMaps.IsPowerNormal 0 G ∧
      CarriesDots N a b F ∧
      CarriesDots N (switchedDrawing a {x, y} ha.2.2)
        (⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩ : SameLink.Drawing (R t)) G ∧
      (∀ S : LinkCobordism (Q s) (Q t),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism (R s) (R t),
        S.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) →
          IsMovieMap N k (switchedDrawing a {x, y} ha.2.2).toDrawnLink
            (SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb).toDrawnLink S
              (G.homologyMap k) := by
  obtain ⟨b, hb, a, p, q, ha, U, m, rfl, hna, hp, hq, hne, hχ, -, hcov, hoQ, hoR, ⟨F', hF'⟩,
      G', hG'⟩ := exists_twinMoveDrawings (N := N) (rests_symm hrestQ) (rests_symm hrestR)
        hshadow hsame hQpair hs hin
  obtain ⟨F, hF, -⟩ := hF'.exists_inverse
  obtain ⟨G, hG, -⟩ := hG'.exists_inverse
  obtain ⟨hF₁, hF₂, hF₃, hF₄⟩ := move_facts (k := k) hN hQ hgenQ hQpair.isPairMove.symm hrestQ
    (.inr ⟨hna, rfl⟩) hχ.symm hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, _, h₃⟩ := hoQ i; ⟨θ, o', o, h₂, h₁, h₃⟩) hF
  obtain ⟨hG₁, hG₂, hG₃, hG₄⟩ := move_facts (k := k) hN hR hgenR hRmove hrestR
    (a := switchedDrawing a {p, q} ha.2.2)
    (b := ⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩) (.inr ⟨hna, rfl⟩) hχ.symm hcov
    (fun i => let ⟨θ, o, o', h₁, h₂, _, h₃⟩ := hoR i; ⟨θ, o', o, h₂, h₁, h₃⟩) hG
  exact ⟨a, p, q, ha, b, hb, U, F, G, hna, hp, hq, hne, hF₁, hG₁, hF₂, hG₂, hF₃, hG₃, hF₄,
    hG₄⟩

end FurtherProofs.LasagnaBraid

end
