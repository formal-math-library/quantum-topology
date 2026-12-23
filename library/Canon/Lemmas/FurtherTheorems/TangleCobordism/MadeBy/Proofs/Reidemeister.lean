/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Inside
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.MoveStrands
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Renumbered

/-!
# Matchings made by Reidemeister moves

If the marks of two frames off the disc of a Reidemeister move are matched, and in the disc there
are only the marks that must be, then the move makes the matching of the marked diagrams.

## Main results

* `FurtherTheorems.TangleCobordism.IsReidemeisterStepIn.markedLinksAgreeOff`: the marked links agree
  off the disc.
* `FurtherTheorems.TangleCobordism.IsReidemeisterStepIn.exists_strands`: the strands in the disc.
* `FurtherTheorems.TangleCobordism.IsReidemeisterStepIn.isMadeBy`
-/

open scoped Manifold ContDiff
open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {c : EuclideanSpace ℝ (Fin 2)}
  {r : ℝ}

section Triangle

/-- Of the two strands at a crossing of a triangle the one with the smaller number is in front. -/
theorem isOver_iff_of_slidesTriangle {n : ℕ} {D D' : PlaneDiagram n} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') (m : Fin 3) :
    (D.IsOver (![i, j, k] m) (![x.1, x.2, y.2] m) ↔ m = 0) ∧
      (D.IsOver (![i, j, k] m) (![y.1, z.1, z.2] m) ↔ m ≠ 2) := by
  have ht := h.2.1
  obtain ⟨hx, hy, hz⟩ := ht.2.2.2.2.2.2.2
  have hx' := (D.isOver_xor ht.mem_top_middle.2.2 h.not_sameParam_top_middle).1 hx
  have hy' := (D.isOver_xor ht.mem_top_bottom.2.2 h.not_sameParam_top_bottom).1 hy
  have hz' := (D.isOver_xor ht.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom).1 hz
  fin_cases m <;> simp [hx, hy, hz, hx', hy', hz']

/-- The points of a strand of a triangle at its two crossings. -/
theorem apply_eq_corner {n : ℕ} {D : PlaneDiagram n} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z : ℝ × ℝ}
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) (m : Fin 3) :
    D (![i, j, k] m) (![x.1, x.2, y.2] m) = ![D i x.1, D i y.1, D j z.1] (![0, 0, 1] m) ∧
      D (![i, j, k] m) (![y.1, z.1, z.2] m) = ![D i x.1, D i y.1, D j z.1] (![1, 2, 2] m) := by
  fin_cases m
  exacts [⟨rfl, rfl⟩, ⟨h.mem_top_middle.2.2.symm, rfl⟩,
    ⟨h.mem_top_bottom.2.2.symm, h.mem_middle_bottom.2.2.symm⟩]

/-- A dart at a crossing is on the strand that passes as it does. -/
theorem dartPoint_eq_circlePoint {d : X.1.Dart} {j : Fin F.n} {t : ℝ}
    (h : F.diagram j t = F.dartPoint d) (ho : F.diagram.IsOver j t ↔ X.1.isOver d = true) :
    dartPoint F (.inl d) = circlePoint j t := by
  by_contra hne
  have h1 := F.diagram.isOver_xor h fun he => hne (circlePoint_eq_iff.2 he.symm)
  rw [ho, PD.marking_isOver_iff F.isMarking.1 F.isMarking.2.1 F.isMarking.2.2.1 d] at h1
  exact iff_not_self h1

variable {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n} {D : PlaneDiagram F.n} {D' : PlaneDiagram G.n} {i j k : Fin F.n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- A family of links that makes a third move carries the crossings of every strand along. -/
theorem dartPoint_eq_of_slidesTriangle (hE : Knot.IsTrace F G E Φ e) (hD : D.IsProjectionOf (Φ 1))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ Knot.vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ Knot.vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ Knot.vertCylinder (Metric.closedBall c r)))
    (h : F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z')
    (h' : G.diagram.SlidesTriangle D' c r (e i) (e j) (e k) a b a' b' a'' b'' x' y' z' x y z)
    {d : X.1.Dart} {d' : Y.1.Dart} (hd : Knot.CarriesDart F G Φ e d d') (m : Fin 3) :
    (dartPoint F (.inl d) = circlePoint (![i, j, k] m) (![x.1, x.2, y.2] m) →
      dartPoint G (.inl d') = circlePoint (![e i, e j, e k] m) (![x'.1, x'.2, y'.2] m)) ∧
    (dartPoint F (.inl d) = circlePoint (![i, j, k] m) (![y.1, z.1, z.2] m) →
      dartPoint G (.inl d') = circlePoint (![e i, e j, e k] m) (![y'.1, z'.1, z'.2] m)) := by
  have hF := hasFace_of_slidesTriangle h
  have harcs : ∀ o u, F.diagram o u ∈ Metric.closedBall c r ↔ ∃ m,
      PlaneDiagram.OnArc (![i, j, k] m) (![a, a', a''] m) (![b, b', b''] m) o u :=
    fun o u => (h.changedInDisc.2.1.1 o u).trans (by simp [Fin.exists_fin_succ])
  have hDG : ∀ o u, D o u = G.diagram (e o) u := fun o u => by
    rw [hD.1, hE.2.2.1, G.isProjectionOf.1]
  have key : ∀ {l : Fin 3}, F.dartPoint d = ![F.diagram i x.1, F.diagram i y.1, F.diagram j z.1] l →
      G.dartPoint d' = ![G.diagram (e i) x'.1, G.diagram (e i) y'.1, G.diagram (e j) z'.1] l := by
    intro l hl
    obtain ⟨m, m', u₀, hu₀, v₀, hv₀, u₁, hu₁, v₁, hv₁, e₀, e₁⟩ :=
      hE.exists_arcs_of_carriesDart hfix Metric.isClosed_closedBall harcs
        (fun m m' hne o u hm hm' => by
          obtain ⟨v, hv, hs⟩ := hm.exists_sameParam
          obtain ⟨v', hv', hs'⟩ := hm'.exists_sameParam
          exact hne (hF.eq_of_eq hv hv' (circlePoint_eq_iff.2 (hs.symm.trans hs'))).1)
        hD hd (by
          rw [hl]
          refine Metric.ball_subset_closedBall ?_
          fin_cases l
          exacts [h.apply_top_middle_mem_ball, h.apply_top_bottom_mem_ball,
            h.apply_middle_bottom_mem_ball])
    obtain ⟨l', hl₀, hl₁⟩ := Knot.IsTrace.exists_corner_of_arcs h hu₀ hv₀ hu₁ hv₁ e₀ e₁
    rw [Knot.IsTrace.eq_of_corner_eq h (hl₀.trans hl), hDG, hDG, hDG] at hl₁
    exact hl₁.symm
  have hover : ∀ {o u}, dartPoint F (.inl d) = circlePoint o u →
      (F.diagram.IsOver o u ↔ Y.1.isOver d' = true) := fun {o u} hu => by
    rw [hE.isOver_eq_of_carriesDart hd,
      PD.marking_isOver_iff F.isMarking.1 F.isMarking.2.1 F.isMarking.2.2.1 d]
    exact (F.diagram.over_iff_of_sameParam (circlePoint_eq_iff.1 hu)).symm
  have hpt : ∀ {o u}, dartPoint F (.inl d) = circlePoint o u → F.dartPoint d = F.diagram o u :=
    fun {o u} hu => F.diagram.apply_eq_of_sameParam (circlePoint_eq_iff.1 hu)
  obtain ⟨h1, h2⟩ := apply_eq_corner h.2.1 m
  obtain ⟨h1', h2'⟩ := apply_eq_corner h'.2.1 m
  obtain ⟨h3, h4⟩ := isOver_iff_of_slidesTriangle h m
  obtain ⟨h3', h4'⟩ := isOver_iff_of_slidesTriangle h' m
  refine ⟨fun hm => dartPoint_eq_circlePoint ?_ ?_, fun hm => dartPoint_eq_circlePoint ?_ ?_⟩
  · rw [h1', key ((hpt hm).trans h1)]
  · rw [h3', ← h3, hover hm]
  · rw [h2', key ((hpt hm).trans h2)]
  · rw [h4', ← h4, hover hm]

end Triangle

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}

/-- The marked links before and after a Reidemeister move agree off its disc. -/
theorem IsReidemeisterStepIn.markedLinksAgreeOff (hE : IsReidemeisterStepIn F G E s c r)
    (h : MarksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r)) :
    MarkedLinksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r) := by
  obtain ⟨Φ, e, D, t₀, htr, hD, -, -, -, hfix, hmove, -⟩ := hE
  have hDG : ∀ i t, D i t = G.diagram (e i) t := fun i t => by
    rw [hD.1, htr.2.2.1, G.isProjectionOf.1]
  have h1 := fun i t => hfix 1 (right_mem_Icc.2 zero_le_one) i t
  simp only [htr.2.2.1, Knot.vertCylinder, mem_preimage, ← F.isProjectionOf.1,
    ← G.isProjectionOf.1] at h1
  have h2 := eq_of_move hmove
  simp only [hDG] at h2
  exact h.markedLinksAgreeOff_of_forall (linksAgreeOff_of_forall Metric.isClosed_closedBall
    (fun i t => (h1 i t).1) fun i t => (h1 i t).2) Metric.isClosed_closedBall Metric.isOpen_ball
    Metric.ball_subset_closedBall h2.1 h2.2

/-- In the disc of a Reidemeister move the two links run in strands with the same ends.  There are
one or two strands without crossings on one side, which bound a face on the other side, or there are
three strands that bound a face on both sides, and the move exchanges the crossings of every strand.
-/
theorem IsReidemeisterStepIn.exists_strands (hE : IsReidemeisterStepIn F G E s c r) :
    ∃ (k : ℕ) (i : Fin k → Fin F.n) (i' : Fin k → Fin G.n) (a b u v u' v' : Fin k → ℝ),
      (∀ m t, planePoint F (circlePoint (i m) t) ∉ Metric.ball c r →
        planePoint F (circlePoint (i m) t) = planePoint G (circlePoint (i' m) t)) ∧
      ((k ∈ ({1, 2} : Set ℕ) ∧
        (HasStrands F (Metric.ball c r) i a b ∧ (∀ d, F.dartPoint d ∉ Metric.ball c r) ∧
            HasFace G (Metric.ball c r) i' a b u' v' ∨
          HasFace F (Metric.ball c r) i a b u v ∧ HasStrands G (Metric.ball c r) i' a b ∧
            ∀ d, G.dartPoint d ∉ Metric.closedBall c r)) ∨
      k = 3 ∧ HasFace F (Metric.ball c r) i a b u v ∧ HasFace G (Metric.ball c r) i' a b u' v' ∧
        ∀ d d', s.dart d d' → Y.2.out d' = X.2.out d ∧ ∀ m,
          (dartPoint F (.inl d) = circlePoint (i m) (u m) →
            dartPoint G (.inl d') = circlePoint (i' m) (v' m)) ∧
          (dartPoint F (.inl d) = circlePoint (i m) (v m) →
            dartPoint G (.inl d') = circlePoint (i' m) (u' m))) := by
  obtain ⟨Φ, e, D, t₀, htr, hD, -, -, -, hfix, hmove, hT⟩ := hE
  have hDG : ∀ o t, D o t = G.diagram (e o) t := fun o t => by
    rw [hD.1, htr.2.2.1, G.isProjectionOf.1]
  have hag : ∀ {i : Fin F.n} {i' : Fin G.n}, i' = e i → ∀ t,
      planePoint F (circlePoint i t) ∉ Metric.ball c r →
        planePoint F (circlePoint i t) = planePoint G (circlePoint i' t) := by
    rintro i _ rfl t ht
    rw [planePoint_circlePoint] at ht ⊢
    rw [planePoint_circlePoint, ← hDG, (eq_of_move hmove).1 _ _ ht]
  have hU : Metric.ball c r ⊆ Metric.closedBall c r := Metric.ball_subset_closedBall
  obtain ⟨D₁, r1, r2, r3, r4, r5⟩ := exists_renumbered hD G.isProjectionOf htr.2.2.1 F.diagram
  rcases hmove with ⟨i, a, b, u, v, hk | hk⟩ | ⟨i, j, a, b, a', b', p, q, hk | hk⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk⟩
  · exact ⟨1, fun _ => i, fun _ => e i, _, _, 0, 0, _, _, fun _ => hag rfl,
      .inl ⟨.inl rfl, .inl ⟨hasStrands_of_addsKink hk hk.1.2.1, fun d hd =>
        hk.notMem_crossings_of_mem_closedBall (hU hd) (F.isMarking.apply_mem_crossings d),
        hasFace_of_addsKink (r1 hk)⟩⟩⟩
  · exact ⟨1, fun _ => i, fun _ => e i, _, _, _, _, 0, 0, fun _ => hag rfl,
      .inl ⟨.inl rfl, .inr ⟨hasFace_of_addsKink hk, hasStrands_of_addsKink (r2 hk) (r2 hk).1.2.1,
        fun d hd => (r2 hk).notMem_crossings_of_mem_closedBall hd
          (G.isMarking.apply_mem_crossings d)⟩⟩⟩
  · exact ⟨2, _, _, _, _, 0, 0, _, _, fun m => hag (by fin_cases m <;> rfl),
      .inl ⟨.inr rfl, .inl ⟨hasStrands_of_addsBigon hk hk.1.2.1, fun d hd =>
        hk.notMem_crossings_of_mem_closedBall (hU hd) (F.isMarking.apply_mem_crossings d),
        hasFace_of_addsBigon (r3 hk)⟩⟩⟩
  · exact ⟨2, _, _, _, _, _, _, 0, 0, fun m => hag (by fin_cases m <;> rfl),
      .inl ⟨.inr rfl, .inr ⟨hasFace_of_addsBigon hk, hasStrands_of_addsBigon (r4 hk) (r4 hk).1.2.1,
        fun d hd => (r4 hk).notMem_crossings_of_mem_closedBall hd
          (G.isMarking.apply_mem_crossings d)⟩⟩⟩
  · have hk' := (r5 hk).reverse
    refine ⟨3, _, _, _, _, _, _, _, _, fun m => hag (by fin_cases m <;> rfl),
      .inr ⟨rfl, hasFace_of_slidesTriangle hk, hasFace_of_slidesTriangle hk',
        fun d d' hd => ⟨((hT.1 d d').1 hd).2.2.1, fun m => ?_⟩⟩⟩
    have h1 := dartPoint_eq_of_slidesTriangle htr hD hfix hk hk' ((hT.1 d d').1 hd) m
    have h2 : ![x.1, x.2, y.2] m < ![y.1, z.1, z.2] m ∧
          ![y'.1, z'.1, z'.2] m < ![x'.1, x'.2, y'.2] m ∨
        ![y.1, z.1, z.2] m < ![x.1, x.2, y.2] m ∧
          ![x'.1, x'.2, y'.2] m < ![y'.1, z'.1, z'.2] m := by
      fin_cases m
      exacts [hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rwa [min_eq_left h2.le, max_eq_right h2.le, min_eq_right h3.le, max_eq_left h3.le]
    · rw [min_eq_right h2.le, max_eq_left h2.le, min_eq_left h3.le, max_eq_right h3.le]
      exact h1.symm

/-- A matching of marked frames by the marks off the disc of a Reidemeister move, where there are
only the marks that must be, is made by the move. -/
theorem IsReidemeisterStepIn.isMadeBy (hE : IsReidemeisterStepIn F G E s c r)
    (hk : s.kind = .reidemeister)
    (h : MarksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r))
    (hm : ∀ l, 0 < M.linkMarking.loopMarks l) (hm' : ∀ l, 0 < M'.linkMarking.loopMarks l) :
    (ofMarks τ).IsMadeBy s := by
  have H := hE.markedLinksAgreeOff h
  obtain ⟨k, i, i', a, b, u, v, u', v', he, hS⟩ := hE.exists_strands
  obtain ⟨Φ, e, D, t₀, htr, hD, -, -, -, hfix, hmove, hT⟩ := hE
  have hU : IsClosed (Metric.closedBall c r) := Metric.isClosed_closedBall
  have hVU : Metric.ball c r ⊆ Metric.closedBall c r := Metric.ball_subset_closedBall
  have hV : ∀ d : X.1.Dart, matchEnds τ (Sum.inl d.1) = none → F.dartPoint d ∈ Metric.ball c r :=
    fun d hd => by
      by_contra h1
      rw [dartPoint_eq_of_fst_eq F (d := d) (e := (d.1, 0)) rfl] at h1
      obtain ⟨c', h2, -⟩ := H.exists_crossing h1
      rw [hd] at h2
      exact Option.not_mem_none _ h2
  suffices key : (∀ c', F.dartPoint (c', 0) ∈ Metric.ball c r → matchEnds τ (Sum.inl c') = none) ∧
      (ofMarks τ).HasDistinctBoundary ∧ (ofMarks τ.symm).HasDistinctBoundary ∧
      (∀ d, F.dartPoint d ∈ Metric.ball c r → τ (M.linkMarking.markAt d) ≠ none →
        F.dartPoint (X.1.edge (X.1.opp d)) ∈ Metric.ball c r →
          ∀ d', s.dart (X.1.edge (X.1.opp d)) d' →
            M'.linkMarking.markAt d' ∈ τ (M.linkMarking.markAt d)) ∧
      (ofMarks τ).HasShape .reidemeister by
    obtain ⟨h1, h2, h3, h4, h5⟩ := key
    refine ⟨hm, hm', fun r r' hr => ?_, h2, symm_ofMarks ▸ h3,
      fun x x' hx => locationFollows_of_tracksFamily hT ?_,
      fun d hd hx hd' _ => h4 d (hV _ hd) hx (hV _ hd'), hk ▸ h5⟩
    · obtain ⟨h6, h7⟩ := H.kind_eq_of_mem h1 hr
      refine ⟨h6, (mem_matchEnds.1 hr).1, fun c' c'' h8 h9 => ?_⟩
      obtain ⟨h10, h11⟩ := h7 c' c'' h8 h9
      have h12 := H.dartPoint_notMem h10
      rw [dartPoint_eq_of_fst_eq F (d := (c', 0))
        (e := (c', outIndex (linkOrientation X.1 X.2) c')) rfl] at h12
      exact (hT.1 _ _).2 ((htr.carriesDart_iff_of_notMem (fun t ht => hfix t ht) h12 hU _).2
        ⟨h11.dartPoint_eq, h11.out_eq, h11.isOver_eq H.links h12⟩)
    · obtain ⟨i, t, hi⟩ := exists_circlePoint_eq (M.mark (M.linkIndex x))
      rw [← hi, ← H.mark_eq (e := e) (fun i t ht => ?_) hx hi]
      · rfl
      · rw [← (eq_of_move hmove).1 i t ht, hD.1, htr.2.2.1, G.isProjectionOf.1]
  have he' : HasStrands F (Metric.ball c r) i a b → ∀ m,
      planePoint F (circlePoint (i m) (a m)) = planePoint G (circlePoint (i' m) (a m)) ∧
        planePoint F (circlePoint (i m) (b m)) = planePoint G (circlePoint (i' m) (b m)) :=
    fun hF m => ⟨he m _ (hF.planePoint_notMem m).1, he m _ (hF.planePoint_notMem m).2⟩
  rcases hS with ⟨hk, ⟨hF, hc, hG⟩ | ⟨hF, hG, hc⟩⟩ | ⟨rfl, hF, hG, hR⟩
  · have h1 := H.hasInside_strands h.notMem hF hc hG (he' hF)
    have h2 := H.symm.boundsFace h.notMem' hG
    rw [Nat.card_fin] at h1 h2
    exact ⟨fun c' hc' => absurd hc' (hc _), h1.2, h2.2.1, fun d hd => absurd hd (hc _),
      .inr ⟨k, hk, .inl ⟨h1.1, symm_ofMarks ▸ h2.1⟩⟩⟩
  · have h1 := H.boundsFace h.notMem hF
    have h2 := H.symm.hasInside_strands h.notMem' hG (fun d hd => hc d (hVU hd)) hF fun m =>
      ⟨(he' hF.toHasStrands m).1.symm, (he' hF.toHasStrands m).2.symm⟩
    rw [Nat.card_fin] at h1 h2
    refine ⟨h1.2.2, h1.2.1, h2.2, fun d _ _ hd d' hdd => ?_,
      .inr ⟨k, hk, .inr ⟨h1.1, symm_ofMarks ▸ h2.1⟩⟩⟩
    rw [← htr.dartPoint_eq_of_carriesDart hfix hU ((hT.1 _ _).1 hdd) (.inr (hc d'))] at hd
    exact absurd (hVU hd) (hc d')
  · have h1 := H.boundsFace h.notMem hF
    have h2 := H.symm.boundsFace h.notMem' hG
    rw [Nat.card_fin] at h1 h2
    exact ⟨h1.2.2, h1.2.1, h2.2.1, fun d hd hx _ d' hdd => H.markAt_mem_of_exchange h.notMem hF hG
      h.notMem' (he' hF.toHasStrands) hR hd hx hdd, .inl ⟨h1.1, symm_ofMarks ▸ h2.1⟩⟩

end FurtherTheorems.TangleCobordism
