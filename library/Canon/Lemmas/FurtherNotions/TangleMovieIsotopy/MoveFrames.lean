/-
Reidemeister moves between frames with other names.
-/
import Canon.Lemmas.BarNatan.Union.StepNames
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownNames

/-!
# Reidemeister moves between frames with other names

Relabellings change the names of the darts and of the closed curves in the frames of a Reidemeister
move, and nothing else.  So a Reidemeister move between two relabellings is shown by the cobordism
that shows the step which the curves tell that all three of them keep.

## Main results

* `FurtherNotions.isReidemeisterStep_frame`: a Reidemeister move between relabelled frames.
* `FurtherNotions.exists_isRealizedBy_of_made`, `FurtherNotions.exists_isRealizedBy_of_removed`: a move that
  makes all crossings of its disk, or removes them, between two relabellings.
-/

open BarNatan Diagram Knot

namespace FurtherNotions

section Frames

variable {X X' Y Y' : OrientedTangleDiagram []} {eX : Fin X.numCrossings ≃ Fin X'.numCrossings}
  {rX : Fin X.numCrossings → Fin 4} {πX : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
  {eY : Fin Y.numCrossings ≃ Fin Y'.numCrossings} {rY : Fin Y.numCrossings → Fin 4}
  {πY : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops} (hX : X.IsRelabelling X' eX rX πX)
  (hY : Y.IsRelabelling Y' eY rY πY) {F : Frame X.toCode} {G : Frame Y.toCode}

/-- A Reidemeister move, between frames with other names. -/
theorem isReidemeisterStep_frame {E : LinkCobordism F.link G.link}
    {s : Knot.MovieStep X.toCode Y.toCode} (hs : IsReidemeisterStep F G E s)
    {t : Knot.MovieStep X'.toCode Y'.toCode}
    (ht : (∀ d d', t.dart (hX.mapDart d) (hY.mapDart d') ↔ s.dart d d') ∧
      (∀ j j', t.loop (πX j) (πY j') ↔ s.loop j j') ∧
      (∀ j d', t.loopDart (πX j) (hY.mapDart d') ↔ s.loopDart j d') ∧
      ∀ d j', t.dartLoop (hX.mapDart d) (πY j') ↔ s.dartLoop d j') :
    IsReidemeisterStep (hX.frame F) (hY.frame G) E t := by
  obtain ⟨Φ, e, D, c, r, t₀, h1, h2, h3, h4, h5, h6, h7, hd, hl, hld, hdl⟩ := hs
  obtain ⟨td, tl, tld, tdl⟩ := ht
  refine ⟨Φ, e, D, c, r, t₀, h1, h2, h3, h4, h5, h6, h7, fun d d' => ?_, fun j j' => ?_,
    fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    refine (td d d').trans ((hd d d').trans ?_)
    unfold CarriesDart
    rw [← hX.mapDart_rot, ← hY.mapDart_rot, hX.frame_comp, hX.frame_comp, hY.frame_comp,
      hY.frame_comp, hX.frame_par, hX.frame_par, hY.frame_par, hY.frame_par, hX.out_mapDart,
      hY.out_mapDart]
    exact Iff.rfl
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨j', rfl⟩ := πY.surjective j'
    refine (tl j j').trans ((hl j j').trans ?_)
    rw [hX.frame_loop, hY.frame_loop]
    exact Iff.rfl
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    refine (tld j d').trans ((hld j d').trans ?_)
    rw [hX.frame_loop, hY.frame_comp]
    exact Iff.rfl
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨j', rfl⟩ := πY.surjective j'
    refine (tdl d j').trans ((hdl d j').trans ?_)
    rw [hX.frame_comp, hY.frame_loop]
    exact Iff.rfl

end Frames

section Placed

/-- The inverse of a relabelling keeps the same curves, read backwards. -/
theorem keeps_relabel_symm {X Y : OrientedTangleDiagram []} {e r π} (h : X.IsRelabelling Y e r π)
    (u u') : (TangleStep.relabel _ _ _ h.symm).Keeps u' u ↔
      (TangleStep.relabel e r π h).Keeps u u' := by
  obtain ⟨f, hf, -, hk⟩ := exists_isCarried h
  obtain ⟨g, hg, hi, hk'⟩ := exists_isCarried h.symm
  have key : ∀ x, g (f x) = x := fun x => by
    rcases x.exists_rep with ⟨q | ⟨c, p⟩, rfl⟩ | ⟨l, rfl⟩
    · exact q.elim0
    · refine (congrArg g (hf.thru (Sum.inr ⟨c, p⟩))).trans ((hg.thru _).trans ?_)
      exact congrArg (fun d : X.toCode.1.Dart => (Curves.thru (Sum.inr ⟨d.1, d.2⟩) : X.Strand))
        (h.mapDart_symm (c, p))
    · exact (congrArg g (hf.closed l)).trans ((hg.closed _).trans
        (congrArg Curves.closed (π.symm_apply_apply l)))
  rw [hk, hk', ← hi.eq_iff (a := f _), key, eq_comm]

variable {W V A B : OrientedTangleDiagram []} {e : Fin W.numCrossings ≃ Fin A.numCrossings}
  {r : Fin W.numCrossings → Fin 4} {π : Fin W.arcs.loops ≃ Fin A.arcs.loops}
  {e' : Fin V.numCrossings ≃ Fin B.numCrossings} {r' : Fin V.numCrossings → Fin 4}
  {π' : Fin V.arcs.loops ≃ Fin B.arcs.loops} (h : W.IsRelabelling A e r π)
  (h' : V.IsRelabelling B e' r' π') {κ : W.Strand → V.Strand → Prop}
  {K : A.Strand → B.Strand → Prop}
  (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ K (A.curve v) (B.curve v') ∧
    (TangleStep.relabel e' r' π' h').Keeps u' v') ↔ κ (W.curve u) (V.curve u'))

include hK in
/-- **A move between relabellings.** -/
theorem isReidemeisterStep_of_keeps {Z₀ : Frame W.toCode} {Z₁ : Frame V.toCode}
    {E : LinkCobordism Z₀.link Z₁.link} (hs : IsReidemeisterStep Z₀ Z₁ E (stepOfCurves κ)) :
    IsReidemeisterStep (h.frame Z₀) (h'.frame Z₁) E (stepOfCurves K) ∧
      ((∀ x c c', κ (Curves.thru (Sum.inr x)) c → κ (Curves.thru (Sum.inr x)) c' → c = c') →
        ∀ x c c', K (Curves.thru (Sum.inr x)) c → K (Curves.thru (Sum.inr x)) c' → c = c') := by
  obtain ⟨R, rfl, rfl, hπ⟩ := h.exists_renaming
  obtain ⟨S, rfl, rfl, hπ'⟩ := h'.exists_renaming
  have key : ∀ x y, K (R.strand x) (S.strand y) ↔ κ x y := fun x y => by
    obtain ⟨u, rfl⟩ := W.curve_surjective x
    obtain ⟨u', rfl⟩ := V.curve_surjective y
    rw [← hK]
    constructor
    · intro hk
      obtain ⟨v, hv⟩ := A.curve_surjective (R.strand (W.curve u))
      obtain ⟨v', hv'⟩ := B.curve_surjective (S.strand (V.curve u'))
      exact ⟨v, v', (TangleStep.keeps_relabel_iff R h hπ u v).2 hv.symm, hv ▸ hv' ▸ hk,
        (TangleStep.keeps_relabel_iff S h' hπ' u' v').2 hv'.symm⟩
    · rintro ⟨v, v', h1, h2, h3⟩
      rwa [(TangleStep.keeps_relabel_iff R h hπ u v).1 h1,
        (TangleStep.keeps_relabel_iff S h' hπ' u' v').1 h3]
  refine ⟨isReidemeisterStep_frame h h' hs (stepOfCurves_relabel h h' hπ hπ' key),
    fun hf x c c' h1 h2 => ?_⟩
  obtain ⟨d, hd⟩ := h.mapDart_surjective (x.1, x.2)
  have hx : R.strand (Curves.thru (Sum.inr ⟨d.1, d.2⟩)) = Curves.thru (Sum.inr x) :=
    (R.strand_thru _).trans
      (congrArg (fun d : A.toCode.1.Dart => (Curves.thru (Sum.inr ⟨d.1, d.2⟩) : A.Strand)) hd)
  obtain ⟨c, rfl⟩ := S.bijective.2 c
  obtain ⟨c', rfl⟩ := S.bijective.2 c'
  rw [← hx, key] at h1 h2
  exact congrArg S.strand (hf _ c c' h1 h2)

end Placed

section Moves

variable {W V A B : OrientedTangleDiagram []} {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}
  (hL : L.numCrossings = 0) (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
  {κ : W.Strand → V.Strand → Prop}
  (hκ : ∀ x c c', κ (Curves.thru (Sum.inr x)) c → κ (Curves.thru (Sum.inr x)) c' → c = c')
  {Z₀ : Frame W.toCode} {Z₁ : Frame V.toCode} {E : LinkCobordism Z₀.link Z₁.link}
  (hs : IsReidemeisterStep Z₀ Z₁ E (stepOfCurves κ))

include hL hL' hκ hs

/-- A move that makes all crossings of its disk, between two relabellings. -/
theorem exists_isRealizedBy_of_made {σ : LocalStep L L'} (hσ : σ.kind = .reidemeister)
    {τ : TangleStep A B} (hτ : τ.interaction = some ⟨s₀, L, L', σ⟩) {e r π}
    (h : W.IsRelabelling A e r π) {e' r' π'} (h' : B.IsRelabelling V e' r' π')
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      (TangleStep.relabel e' r' π' h').Keeps v' u') ↔ κ (W.curve u) (V.curve u')) :
    ∃ τ' : BarNatan.MovieStep A B, τ'.toTangle = τ ∧
      τ'.toKnot.IsRealizedBy (h.frame Z₀) (h'.symm.frame Z₁) E := by
  obtain ⟨d, ss, D, T, m, J, ν, hJ, m', J', ν', hJ', hτ⟩ := exists_act τ hτ
  cases hτ
  have hk := TangleStep.keeps_act_iff D σ T J ν hJ J' ν' hJ'
  obtain ⟨h1, h2⟩ := isReidemeisterStep_of_keeps h h'.symm (fun u u' => (exists_congr fun v =>
    exists_congr fun v' => and_congr_right' (and_congr (hk v v').symm
      (keeps_relabel_symm h' v' u'))).trans (hK u u')) hs
  refine ⟨.act D σ T J ν hJ J' ν' hJ', rfl, ?_⟩
  rw [toKnot_act_of_made D T J ν hJ J' ν' hJ' hσ hL hL' hk (h2 hκ)]
  exact h1

/-- A move that removes all crossings of its disk, between two relabellings. -/
theorem exists_isRealizedBy_of_removed {σ : LocalStep L' L} (hσ : σ.kind = .reidemeister)
    {τ : TangleStep B A} (hτ : τ.interaction = some ⟨s₀, L', L, σ⟩) {e r π}
    (h : V.IsRelabelling B e r π) {e' r' π'} (h' : A.IsRelabelling W e' r' π')
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      (TangleStep.relabel e' r' π' h').Keeps v' u') ↔ κ (W.curve u') (V.curve u)) :
    ∃ τ' : BarNatan.MovieStep B A, τ'.toTangle = τ ∧
      τ'.toKnot.IsRealizedBy (h.frame Z₁) (h'.symm.frame Z₀) E.reverse := by
  obtain ⟨d, ss, D, T, m', J', ν', hJ', m, J, ν, hJ, hτ⟩ := exists_act τ hτ
  cases hτ
  have hk' := TangleStep.keeps_act_iff D σ T J' ν' hJ' J ν hJ
  have hk : ∀ v v', D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) v v' ↔ _ := fun v v' =>
    (D.share_swap (Fin.cases (fun _ _ => Iff.rfl) fun _ _ _ => eq_comm) v' v).trans
      ((hk' v' v).trans (share_comm _ _ _ _))
  obtain ⟨h1, h2⟩ := isReidemeisterStep_of_keeps h'.symm h (fun u u' => Iff.trans
    ⟨fun ⟨v, v', a, b, c⟩ => ⟨v', v, c, (hk' v' v).2 ((share_comm _ _ _ _).1 b),
      (keeps_relabel_symm h' v u).1 a⟩, fun ⟨v, v', a, b, c⟩ => ⟨v', v,
        (keeps_relabel_symm h' v' u).2 c, (share_comm _ _ _ _).1 ((hk' v v').1 b), a⟩⟩
    (hK u' u)) hs
  refine ⟨.act D σ T J' ν' hJ' J ν hJ, rfl, ?_⟩
  rw [toKnot_act_of_removed D T J ν hJ J' ν' hJ' hσ hL hL' hk (h2 hκ)]
  exact h1.reverse

end Moves

end FurtherNotions
