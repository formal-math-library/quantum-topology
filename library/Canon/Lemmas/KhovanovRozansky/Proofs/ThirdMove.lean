import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Knot.Movie.ReidemeisterTracks
import Canon.Lemmas.KhovanovRozansky.TriangleDisc

/-!
# A third Reidemeister move has one disc

A step of a movie that is a Reidemeister move keeping the number of crossings is a third move.  If
every dart of the first diagram goes to a dart of the second, the disc of the move is determined.

## Main results

* `KhovanovRozansky.hasDiscOf_of_isShownBy`
-/

namespace KhovanovRozansky

open Canon.LinkHomology

/-- A Reidemeister move that keeps the number of crossings renames the crossings and the free
circles. -/
theorem exists_stepRel_move_eq {S T : Canon.LinkDiagram} (m : ReidemeisterMove S T)
    (hn : S.numCrossings = T.numCrossings) :
    ∃ (f : Fin S.numCrossings ≃ Fin T.numCrossings)
      (g : Fin S.numFreeCircles ≃ Fin T.numFreeCircles),
      (∀ c d, m.stepRel.crossing c d ↔ f c = d) ∧ (∀ k l, m.stepRel.circle k l ↔ g k = l) ∧
        (∀ k y, ¬ m.stepRel.circleSlot k y) ∧ ∀ x l, ¬ m.stepRel.slotCircle x l := by
  cases m with
  | one M => exact absurd M.numCrossings_eq (by omega)
  | two M => exact absurd M.numCrossings_eq (by omega)
  | three M =>
    exact ⟨(Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq),
      finCongr M.numFreeCircles_eq, fun _ _ => eq_comm, fun _ _ => eq_comm, fun _ _ => id,
      fun _ _ => id⟩
  | mirrorThree M =>
    exact ⟨(Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq),
      finCongr M.numFreeCircles_eq, fun _ _ => eq_comm, fun _ _ => eq_comm, fun _ _ => id,
      fun _ _ => id⟩

/-- So does the inverse of one, and a step dressed with relabellings. -/
theorem exists_stepRel_eq {D D' : Canon.LinkDiagram} (μ : DressedStep D D')
    (hk : μ.step.codeKind = .reidemeister) (hn : D.numCrossings = D'.numCrossings) :
    ∃ (f : Fin D.numCrossings ≃ Fin D'.numCrossings)
      (g : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles),
      (∀ c d, μ.stepRel.crossing c d ↔ f c = d) ∧ (∀ k l, μ.stepRel.circle k l ↔ g k = l) ∧
        ∀ k y, ¬ μ.stepRel.circleSlot k y := by
  obtain ⟨S, T, pre, t, post⟩ := μ
  have hST : S.numCrossings = T.numCrossings := by
    have h₁ := Fintype.card_congr pre.crossing
    have h₂ := Fintype.card_congr post.crossing
    simp only [Fintype.card_fin] at h₁ h₂
    omega
  obtain ⟨f, g, hf, hg, hs⟩ : ∃ (f : Fin S.numCrossings ≃ Fin T.numCrossings)
      (g : Fin S.numFreeCircles ≃ Fin T.numFreeCircles),
      (∀ c d, t.stepRel.crossing c d ↔ f c = d) ∧ (∀ k l, t.stepRel.circle k l ↔ g k = l) ∧
        ∀ k y, ¬ t.stepRel.circleSlot k y := by
    cases t with
    | move m =>
      obtain ⟨f, g, hf, hg, hs, -⟩ := exists_stepRel_move_eq m hST
      exact ⟨f, g, hf, hg, hs⟩
    | unmove m =>
      obtain ⟨f, g, hf, hg, -, hs⟩ := exists_stepRel_move_eq m hST.symm
      exact ⟨f.symm, g.symm, fun c d => (hf d c).trans (f.symm_apply_eq.trans eq_comm).symm,
        fun k l => (hg l k).trans (g.symm_apply_eq.trans eq_comm).symm, fun k y => hs y k⟩
    | relabel _ => exact Knot.MoveKind.noConfusion hk
    | birth _ => exact Knot.MoveKind.noConfusion hk
    | death _ => exact Knot.MoveKind.noConfusion hk
    | saddle _ _ => exact Knot.MoveKind.noConfusion hk
  refine ⟨(pre.crossing.trans f).trans post.crossing, (pre.circle.trans g).trans post.circle,
    fun c d => ?_, fun k l => ?_, fun k y h => ?_⟩
  · rw [DressedStep.stepRel_crossing_iff_symm, hf, Equiv.eq_symm_apply]
    rfl
  · rw [DressedStep.stepRel_circle_iff_symm, hg, Equiv.eq_symm_apply]
    rfl
  · rw [DressedStep.stepRel_circleSlot_iff_symm] at h
    exact hs _ _ h

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y} {F : Knot.Frame X}
  {G : Knot.Frame Y} {E : Knot.LinkCobordism F.link G.link}

/-- A third move under which every dart goes somewhere renames the oriented crossings and the free
loops. -/
theorem exists_followsDarts (hs : s.IsShownBy F G E) (hk : s.kind = .reidemeister)
    (hn : X.1.numCrossings = Y.1.numCrossings) (hall : ∀ d, ∃ d', s.dart d d') :
    (∃ σ, FollowsDarts s σ) ∧ (∀ j k k', s.loop j k → s.loop j k' → k = k') ∧
      ∀ j d, ¬ s.loopDart j d := by
  obtain ⟨F', G', -, E', -, -, hr, -, -⟩ := hs
  unfold Knot.MovieStep.IsRealizedBy at hr
  rw [hk] at hr
  obtain ⟨μ, -, -, -, -, -, hμ⟩ := Knot.IsReidemeisterStep.exists_dressedStep hk hr
  obtain ⟨f, g, hf, hg, hno⟩ : ∃ (f : Fin X.1.numCrossings ≃ Fin Y.1.numCrossings)
      (g : Fin X.1.loops ≃ Fin Y.1.loops),
      (∀ x y, s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) ↔ (f x.1, x.2) = y) ∧
        (∀ k l, s.loop k l ↔ g k = l) ∧ ∀ k y, ¬ s.loopDart k (Y.1.slotDart Y.2 y) := by
    obtain ⟨hk', hd, hl, hld, -⟩ := hμ.underlies fun x _ => hall _
    obtain ⟨f, g, hf, hg, hs⟩ := exists_stepRel_eq μ (hk'.trans hk) hn
    refine ⟨f, g, fun x y => ?_, fun k l => (hl k l).trans (hg k l),
      fun k y h => hs k y ((hld k y).1 h)⟩
    rw [Prod.ext_iff]
    exact (hd x y).trans (and_congr (hf x.1 y.1) eq_comm)
  have hout : ∀ d d', s.dart d d' → Y.2.out d' = X.2.out d := fun d d' h => by
    obtain ⟨Φ, e, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := hr
    exact ((ht.1 d d').1 h).2.2.1
  let σ : X.1.Dart ≃ Y.1.Dart :=
    ((X.1.slotDart X.2).symm.trans (f.prodCongr (Equiv.refl _))).trans (Y.1.slotDart Y.2)
  have hσx : ∀ x, σ (X.1.slotDart X.2 x) = Y.1.slotDart Y.2 (f x.1, x.2) := fun x =>
    congrArg (fun x : Fin X.1.numCrossings × Fin 4 => Y.1.slotDart Y.2 (f x.1, x.2))
      ((X.1.slotDart X.2).symm_apply_apply x)
  have hσ : ∀ d d', s.dart d d' ↔ d' = σ d := fun d d' => by
    obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
    obtain ⟨y, rfl⟩ := (Y.1.slotDart Y.2).surjective d'
    rw [hf, hσx, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  refine ⟨⟨σ, hσ, fun d => ?_, σ.injective, fun d => hout _ _ ((hσ _ _).2 rfl)⟩,
    fun j k k' h h' => ((hg _ _).1 h).symm.trans ((hg _ _).1 h'), fun j d h => ?_⟩
  · obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
    exact (congrArg σ (X.1.slotDart_turn X.2 x).symm).trans ((hσx (x.1, x.2 + 1)).trans
      ((Y.1.slotDart_turn Y.2 (f x.1, x.2)).trans (congrArg Y.1.rot (hσx x).symm)))
  · obtain ⟨y, rfl⟩ := (Y.1.slotDart Y.2).surjective d
    exact hno _ _ h

/-- A Reidemeister move that keeps the number of crossings and takes every dart somewhere has one
disc. -/
theorem hasDiscOf_of_isShownBy (hs : s.IsShownBy F G E) (hk : s.kind = .reidemeister)
    (hn : X.1.numCrossings = Y.1.numCrossings) (hall : ∀ d, ∃ d', s.dart d d')
    {L L' : DiscMatching X Y} (hL : L.IsMadeBy s) (hL' : L'.IsMadeBy s) : L'.HasDiscOf L :=
  let ⟨⟨_, hσ⟩, hloop, hdart⟩ := exists_followsDarts hs hk hn hall
  DiscMatching.hasDiscOf_of_numCrossings_eq hL hL' hk hn hσ hloop hdart

end KhovanovRozansky
