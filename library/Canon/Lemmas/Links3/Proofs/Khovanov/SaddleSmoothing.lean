import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Links3.Proofs.Khovanov.SaddleRecord

/-!
# The two sides of a saddle as smoothings of a crossing

A crossing of a record is cut open as a window. With either pair of arcs in the window the record
has the code of the diagram with that crossing smoothed.

## Main result

* `Published3.Links.MovieSteps.isIso_record`
-/

open BarNatan ArcDiagram OrientedTangleDiagram SaddleCut
open Canon (LinkDiagram)
open Diagram.PD (skip unskip skip_unskip unskip_skip skip_ne)

namespace Published3.Links.MovieSteps

variable {R X : OrientedTangleDiagram []} (c : R.toPD.Crossing)
  (κ : Fin X.numCrossings ≃ Fin (R.numCrossings - 1))

/-- The pairing of the ends of a window that a smoothing gives. -/
def windowPairing (b : Bool) : Fin 4 → Fin 4 := bif b then ![1, 0, 3, 2] else ![3, 2, 1, 0]

theorem windowPairing_involutive (b : Bool) : Function.Involutive (windowPairing b) := by
  unfold Function.Involutive
  revert b
  decide

theorem windowPairing_ne (b : Bool) (q : Fin 4) : windowPairing b q ≠ q := by
  revert b q
  decide

theorem smooth_windowDart (b : Bool) (q : Fin 4) :
    R.toPD.smooth (fun _ => b) (windowDart c κ (Sum.inl q)) =
      windowDart c κ (Sum.inl (windowPairing b q)) := by
  have key : ∀ (v b : Bool) (q : Fin 4), (if (decide (q + (if v then 1 else 0) = 1 ∨
      q + (if v then 1 else 0) = 3) == v) = b then q + (if v then 1 else 0) + 1 else
        q + (if v then 1 else 0) - 1) = windowPairing b q + if v then 1 else 0 := by decide
  exact Prod.ext (R.toPD.smooth_fst _ _)
    ((apply_ite Prod.snd _ _ _).trans (key (R.oddOver c) b q))

theorem windowDart_inr_fst_ne (d : Fin X.numCrossings × ZMod 4) :
    (windowDart c κ (Sum.inr d)).1 ≠ c := skip_ne c _

theorem windowNext_involutive : Function.Involutive (windowNext c κ) := fun x =>
  (windowDart c κ).injective <| by
    rw [windowDart_windowNext, windowDart_windowNext]
    exact R.toPD.edge_edge _

/-- The arcs of a smoothing are the curves through the window. -/
theorem windowDart_through (b : Bool) (d : Fin X.numCrossings × ZMod 4) :
    windowDart c κ (through (windowNext c κ) (windowSeam (windowPairing b)) (Sum.inr d)) =
      R.toPD.resolveEdge c b (windowDart c κ (Sum.inr d)) := by
  have ha := windowNext_involutive c κ
  have hb := windowSeam_involutive (D := Fin X.numCrossings × ZMod 4) (windowPairing_involutive b)
  have hstep : ∀ q, throughStep (windowNext c κ) (windowSeam (windowPairing b))
      (Sum.inl q : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)) =
        windowNext c κ (Sum.inl (windowPairing b q)) := fun q =>
    if_neg fun h => windowPairing_ne b q (Sum.inl_injective h)
  have hl : ∀ q : Fin 4, ¬(windowDart c κ (Sum.inl q)).1 ≠ c := fun _ => not_not.2 rfl
  have hne := R.toPD.resolveEdge_fst_ne c b _ (windowDart_inr_fst_ne c κ d)
  unfold Diagram.PD.resolveEdge at hne ⊢
  rw [if_neg (windowDart_inr_fst_ne c κ d)] at hne ⊢
  rw [← windowDart_windowNext] at hne ⊢
  rcases h₀ : windowNext c κ (Sum.inr d) with q | d'
  · rw [h₀] at hne
    rw [if_neg (hl _), smooth_windowDart, ← windowDart_windowNext] at hne ⊢
    rcases h₁ : windowNext c κ (Sum.inl (windowPairing b q)) with q' | d'
    · rw [h₁] at hne
      rw [if_neg (hl _), smooth_windowDart, ← windowDart_windowNext] at hne ⊢
      rcases h₂ : windowNext c κ (Sum.inl (windowPairing b q')) with q'' | d'
      · rw [h₂] at hne
        exact absurd rfl hne
      · refine congrArg _ (through_eq_of_iterate ha hb rfl 2 ?_ rfl)
        show throughStep _ _ (throughStep _ _ (windowNext c κ (Sum.inr d))) = _
        rw [h₀, hstep, h₁, hstep, h₂]
    · rw [if_pos (windowDart_inr_fst_ne c κ d')]
      refine congrArg _ (through_eq_of_iterate ha hb rfl 1 ?_ rfl)
      show throughStep _ _ (windowNext c κ (Sum.inr d)) = _
      rw [h₀, hstep, h₁]
  · rw [if_pos (windowDart_inr_fst_ne c κ d')]
    exact congrArg _ (through_eq_of_iterate ha hb rfl 0 h₀ rfl)

/-- The circles that a smoothing closes up are the closed curves through the window. -/
theorem card_closedCurve_windowNext (b : Bool) :
    Fintype.card (ClosedCurve (windowNext_involutive c κ)
      (windowSeam_involutive (D := Fin X.numCrossings × ZMod 4) (windowPairing_involutive b))) =
      R.toPD.resolveLoops c b := by
  have hp : ∀ i : ZMod 4,
      ((c, i) : R.toPD.Dart) = windowDart c κ (Sum.inl ((windowPos c).symm i)) :=
    fun i => Prod.ext rfl ((windowPos c).apply_symm_apply i).symm
  have hne : ∀ x, windowNext c κ x ≠ x := fun x h => R.toPD.edge_ne _
    ((windowDart_windowNext c κ x).symm.trans (congrArg _ h))
  have h2 : (windowPos c).symm 2 ≠ windowPairing b ((windowPos c).symm 0) := fun h =>
    (R.toPD.smooth_zero_two_ne (fun _ => b) c).2.2.2.1 (by rw [hp 0, hp 2, smooth_windowDart, h])
  rw [card_closedCurve (windowNext_involutive c κ) hne (windowPairing_involutive b)
    (windowPairing_ne b) (p := (windowPos c).symm 0) (r := (windowPos c).symm 2)
      (fun h => absurd ((windowPos c).symm.injective h) (by decide)) h2]
  have hiff : ∀ i j : Fin 4, windowNext c κ (Sum.inl i) = Sum.inl j ↔
      R.toPD.edge (windowDart c κ (Sum.inl i)) = windowDart c κ (Sum.inl j) := fun i j => by
    rw [← windowDart_windowNext, (windowDart c κ).injective.eq_iff]
  have hleft : ∀ i : Fin 4, (windowNext c κ (Sum.inl i)).isLeft ↔
      (R.toPD.edge (windowDart c κ (Sum.inl i))).1 = c := fun i => by
    rw [← windowDart_windowNext]
    rcases windowNext c κ (Sum.inl i) with q | d
    · exact iff_of_true rfl rfl
    · exact iff_of_false Bool.false_ne_true (windowDart_inr_fst_ne c κ d)
  unfold Diagram.PD.resolveLoops
  simp only [hp, smooth_windowDart, hiff, hleft, ne_eq]

/-- Codes are isomorphic if their crossings can be numbered so that the arcs, the upper strands and
the directions agree. -/
theorem isIso_of_numbering {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    {J : Type*} (f : J ≃ P.Crossing) (g : J ≃ P'.Crossing) (hl : P.loops = P'.loops)
    (he : ∀ d : J × ZMod 4, ∃ d' : J × ZMod 4, P.edge (f d.1, d.2) = (f d'.1, d'.2) ∧
      P'.edge (g d.1, d.2) = (g d'.1, d'.2))
    (hover : ∀ j i, P'.isOver (g j, i) = P.isOver (f j, i))
    (ho : ∀ j i, o'.out (g j, i) = o.out (f j, i)) :
    (P.toLinkDiagram o).IsIso (P'.toLinkDiagram o') := by
  have hv : P.IsIsoVia P' (f.symm.trans g) 0 := by
    refine ⟨hl, fun k i => ?_, fun k i => ?_⟩
    · obtain ⟨j, rfl⟩ := f.surjective k
      obtain ⟨d', h₁, h₂⟩ := he (j, i)
      simpa [h₁] using h₂
    · obtain ⟨j, rfl⟩ := f.surjective k
      simpa using hover j i
  refine hv.isIso_toLinkDiagram fun ⟨k, i⟩ => ?_
  obtain ⟨j, rfl⟩ := f.surjective k
  simpa [Diagram.PD.IsIsoVia.dartEquiv_apply] using ho j i

section Cut

variable (C : SaddleCut X) {L : OrientedTangleDiagram (windowString C.enters)} {τ : Fin 4 → Fin 4}
  {ρ : Fin 4 → Fin 3} (h : IsWindowTangle L τ ρ)

/-- The crossings of a record of a cut keep their upper strands. -/
theorem oddOver_record (j : Fin X.numCrossings) :
    (C.record L).oddOver (C.recordCrossing L h j) = X.oddOver j := by
  show (C.fill L (finSigmaFinEquiv.symm (C.recordCrossing L h j)).1).oddOver _ = _
  rw [symm_recordCrossing]
  rfl

/-- The crossings of a record of a cut keep their directions. -/
theorem start_record (j : Fin X.numCrossings) (i : Fin 4) :
    (C.record L).start (Sum.inr ⟨C.recordCrossing L h j, i⟩) = X.start (Sum.inr ⟨j, i⟩) := by
  show (C.fill L (finSigmaFinEquiv.symm (C.recordCrossing L h j)).1).start _ = _
  rw [symm_recordCrossing]
  rfl

end Cut

section Record

variable {out : R.toPD.Dart → Bool} {enters : Bool} (hout : ∀ d, out (R.toPD.edge d) = !out d)
  (hc : ∀ q, out (windowDart c κ (Sum.inl q)) = ![!enters, enters, !enters, enters] q)
  (hX : ∀ d, out (windowDart c κ (Sum.inr d)) = X.start (Sum.inr ⟨d.1, d.2⟩))

/-- The two records of a crossing cut open as a window are its smoothings. -/
theorem isIso_record {b : Bool} {L : OrientedTangleDiagram (windowString enters)}
    {ρ : Fin 4 → Fin 3} (h : IsWindowTangle L (windowPairing b) ρ)
    (hover : ∀ j, R.oddOver (skip c (κ j)) = X.oddOver j) {o : (R.toPD.resolve c b).Orientation}
    (ho : ∀ d, o.out d = out (R.toPD.resolveDart c b d)) :
    ((crossingCut c κ hout hc hX).record L).linkCode.IsIso
      ((R.toPD.resolve c b).toLinkDiagram o) := by
  let C := crossingCut c κ hout hc hX
  refine isIso_of_numbering (C.recordCrossing L h) κ ?_ (fun d => ?_) (fun j i => ?_) fun j i => ?_
  · show (C.record L).arcs.loops = R.arcs.loops + R.toPD.resolveLoops c b
    rw [← card_closedCurve_windowNext c κ b, ← Fintype.card_fin (C.record L).arcs.loops,
      ← Fintype.card_congr (C.recordLoop L h), Fintype.card_sum, Fintype.card_fin]
    rfl
  · rcases hd : through C.next (windowSeam (windowPairing b)) (Sum.inr d) with q | d'
    · have hfix := b_through C.next_involutive (windowSeam_involutive h.involutive)
        (z := (Sum.inr d : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4))) rfl
      rw [hd] at hfix
      exact absurd (Sum.inl_injective hfix) (h.apply_ne q)
    · exact ⟨d', congrArg dartOf (C.record_pair L h hd),
        R.toPD.resolveDart_injective c b ((R.toPD.resolveDart_edge c b _).trans
          ((windowDart_through c κ b d).symm.trans (congrArg _ hd)))⟩
  · exact congrArg (decide (i = 1 ∨ i = 3) == ·) ((hover j).trans (oddOver_record C h j).symm)
  · exact (ho _).trans ((hX (j, i)).trans (start_record C h j i).symm)

end Record

end Published3.Links.MovieSteps
