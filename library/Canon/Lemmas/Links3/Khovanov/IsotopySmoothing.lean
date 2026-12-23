/-
The isotopies of the smoothings of isotopic link diagrams.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Links3.Khovanov.IsotopyMap

/-!
# The isotopies of smoothings

An isotopy of link diagrams is also one of the diagrams in which corresponding crossings are
smoothed.

## Main results

* `Published3.Khovanov.CodeIsotopy.exists_carries`: what an isotopy does to the labels of circles
  determines it.
* `Published3.Khovanov.CodeIsotopy.exists_resolve`: the isotopy of the smoothings.
-/

namespace Diagram.PD

variable {D : PD} {c : D.Crossing} {b : Bool}

/-- A dart at a smoothed crossing lies on one of the two arcs of the smoothing. -/
theorem exists_dartCircle_eq (d : D.Dart) (b : Bool) : ∃ j : ZMod 4, (j = 0 ∨ j = 2) ∧
    ∀ s : D.State, s d.1 = b → D.dartCircle s d = D.dartCircle s (d.1, j) := by
  have h : ∀ j, d = D.smooth (fun _ => b) (d.1, j) → ∀ s : D.State, s d.1 = b →
      D.dartCircle s d = D.dartCircle s (d.1, j) := fun j h s hs => by
    rw [D.smooth_eq_of_apply_eq d.1 b hs] at h
    exact (congrArg _ h).trans (D.dartCircle_smooth s _)
  rcases D.eq_of_fst_eq d.1 (fun _ => b) rfl with e | e | e | e
  exacts [⟨0, .inl rfl, fun s _ => congrArg _ e⟩, ⟨0, .inl rfl, h 0 e⟩,
    ⟨2, .inr rfl, fun s _ => congrArg _ e⟩, ⟨2, .inr rfl, h 2 e⟩]

/-- The number of the circle that a smoothing closes up at the dart `0` or at the dart `2`. -/
theorem val_eq_of_dartCircle_eq {s : D.State} (hs : s c = b) {j : ZMod 4} (hj : j = 0 ∨ j = 2)
    {l : Fin (D.resolve c b).loops}
    (h : D.dartCircle s (c, j) = D.circleOf s (D.resolveArc c b (.inr l))) :
    (l : ℕ) = if D.edge (c, 0) = D.smooth (fun _ => b) (c, 0) ∧ j = 2 then D.loops + 1
      else D.loops := by
  have hlt : ¬ l.1 < D.loops := fun hl => by
    rw [D.resolveArc_inr_of_lt c b l hl] at h
    exact D.dartCircle_ne_inr s _ _ h
  have hl : l.1 < D.loops + D.resolveLoops c b := l.2
  rw [D.resolveLoops_eq_detach c b] at hl
  by_cases h0 : D.edge (c, 0) = D.smooth (fun _ => b) (c, 0)
  · have h02 := D.dartCircle_zero_ne_two_of_edge c hs h0
    rcases D.circleOf_resolveArc_inr c (s := s) l hlt with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;>
      rcases hj with rfl | rfl <;> rw [h3] at h
    exacts [h2.trans (if_neg fun h => absurd h.2 (by decide)).symm, absurd h.symm h02,
      absurd h h02, (h2 h0).trans (if_pos ⟨h0, rfl⟩).symm]
  · rw [if_neg h0] at hl
    rw [if_neg fun h => h0 h.1]
    split_ifs at hl <;> omega

end Diagram.PD

namespace Published3.Khovanov.CodeIsotopy

open Diagram Diagram.PD KhovanovB

/-- A relabelling together with what it does to the labels is an isotopy. -/
theorem exists_carries {P Q : PD} {e : P.Crossing ≃ Q.Crossing} {r : P.Crossing → ZMod 4}
    (h : P.IsIsoVia Q e r) (F : EnhancedState P → EnhancedState Q)
    (hs : ∀ S c, (F S).state (e c) = S.state c)
    (hd : ∀ S c i, (F S).labelAt (.inl (e c, i + r c)) = S.labelAt (.inl (c, i)))
    (hl : ∀ l, ∃ l', ∀ S, (F S).labelAt (.inr l') = S.labelAt (.inr l)) :
    ∃ φ : CodeIsotopy P Q, φ.crossing = e ∧ φ.turn = r ∧ ∀ S, φ.Carries S (F S) := by
  choose f hf using hl
  have hinj : Function.Injective f := fun l l' hll => by
    let S : EnhancedState P := ⟨fun _ => false, fun C => decide (C = P.loopCircle _ l)⟩
    have h' : S.labelAt (.inr l) = S.labelAt (.inr l') :=
      (hf l S).symm.trans ((congrArg (fun i => (F S).labelAt (.inr i)) hll).trans (hf l' S))
    exact (Sum.inr.inj ((decide_eq_decide.1 h').1 rfl)).symm
  exact ⟨⟨e, r, .ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by simp [h.loops_eq]⟩), h.2.1, h.2.2⟩, rfl, rfl, fun S => ⟨hs S, hd S, fun l => hf l S⟩⟩

variable {D D' : PD} (φ : CodeIsotopy D D')

/-- **The isotopy of the smoothings.**  An isotopy carries the diagram with a crossing smoothed to
the other diagram with the corresponding crossing smoothed. -/
theorem exists_resolve (c : D.Crossing) (b : Bool) :
    ∃ ψ : CodeIsotopy (D.resolve c b) (D'.resolve (φ.crossing c) b),
      ψ.crossing = skipEquiv φ.crossing c ∧ (ψ.turn = fun k => φ.turn (skip c k)) ∧
        ∀ S, S.state c = b →
          ψ.carry (S.restrict c b) = (φ.carry S).restrict (φ.crossing c) b := by
  have hcar : ∀ S, φ.Carries S (φ.carry S) := fun S => φ.carries_iff.2 rfl
  let F (T : EnhancedState (D.resolve c b)) := (φ.carry T.lift).restrict (φ.crossing c) b
  have hst : ∀ T : EnhancedState (D.resolve c b), (φ.carry T.lift).state (φ.crossing c) = b :=
    fun T => ((hcar T.lift).1 c).trans T.lift_state_self
  have hstate : ∀ T k, (F T).state (skipEquiv φ.crossing c k) = T.state k := fun T k =>
    (congrArg (φ.carry T.lift).state (skip_skipEquiv φ.crossing c k)).trans
      (((hcar T.lift).1 _).trans (T.lift_state_skip k))
  have hdart : ∀ T k i, (F T).labelAt (.inl (skipEquiv φ.crossing c k, i + φ.turn (skip c k))) =
      T.labelAt (.inl (k, i)) := fun T k i => by
    have h1 := resolveCircle_dartCircle (hst T)
      (skipEquiv φ.crossing c k, i + φ.turn (skip c k))
    have h2 := resolveCircle_dartCircle T.lift_state_self (k, i)
    have h3 : (D'.resolveDart (φ.crossing c) b (skipEquiv φ.crossing c k, i + φ.turn (skip c k))) =
      (φ.crossing (skip c k), i + φ.turn (skip c k)) := Prod.ext (skip_skipEquiv φ.crossing c k) rfl
    refine (congrArg (φ.carry T.lift).label (h1.trans (congrArg _ h3))).trans
      (((hcar T.lift).2.1 _ _).trans ?_)
    have h4 := congrArg (fun S => S.labelAt (.inl (k, i))) T.restrict_lift
    exact (congrArg T.lift.label h2.symm).trans h4
  have hloop : ∀ l : Fin (D.resolve c b).loops, ∃ l', ∀ T,
      (F T).labelAt (.inr l') = T.labelAt (.inr l) := fun l => by
    have hT : ∀ T : EnhancedState (D.resolve c b),
        T.lift.label (D.circleOf _ (D.resolveArc c b (.inr l))) = T.labelAt (.inr l) := fun T =>
      (congrArg T.lift.label (resolveCircle_circleOf T.lift_state_self (.inr l))).symm.trans
        (congrArg (fun S => S.labelAt (.inr l)) T.restrict_lift)
    have hF : ∀ T l', (F T).labelAt (.inr l') = (φ.carry T.lift).label
        (D'.circleOf _ (D'.resolveArc (φ.crossing c) b (.inr l'))) := fun T l' =>
      congrArg (φ.carry T.lift).label (resolveCircle_circleOf (hst T) (.inr l'))
    by_cases hl : l.1 < D.loops
    · refine ⟨⟨φ.loop ⟨l, hl⟩, (φ.loop ⟨l, hl⟩).2.trans_le (Nat.le_add_right _ _)⟩, fun T => ?_⟩
      rw [hF, ← hT, resolveArc_inr_of_lt _ _ _ _ hl,
        resolveArc_inr_of_lt _ _ _ _ (φ.loop ⟨l, hl⟩).2]
      exact (hcar T.lift).2.2 ⟨l, hl⟩
    obtain ⟨j, hj⟩ : ∃ j, D.resolveArc c b (.inr l) = D.edgeOf (c, j) := by
      by_cases h : l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => b) (c, 0)
      exacts [⟨0, (dif_neg hl).trans (if_pos h)⟩, ⟨2, (dif_neg hl).trans (if_neg h)⟩]
    obtain ⟨j', hj', hd⟩ := D'.exists_dartCircle_eq (φ.crossing c, j + φ.turn c) b
    have hex : ∀ T : EnhancedState (D.resolve c b), ∃ l',
        D'.dartCircle (φ.carry T.lift).state (φ.crossing c, j') =
          D'.circleOf _ (D'.resolveArc (φ.crossing c) b (.inr l')) := fun T => by
      obtain ⟨x, hx⟩ := D'.exists_circleOf_resolveArc_eq _ (hst T) (D'.edgeOf (φ.crossing c, j'))
      induction x using PD.edge_cases with
      | loop l' => exact ⟨l', hx⟩
      | dart u =>
        rw [D'.circleOf_edgeOf, D'.circleOf_resolveArc_edgeOf _ (hst T), ← hd _ (hst T)] at hx
        obtain ⟨w, hw⟩ := D.exists_resolveDart_eq c b
          (u := φ.isIsoVia.dartEquiv.symm (D'.resolveDart (φ.crossing c) b u)) fun h =>
            D'.resolveDart_fst_ne _ b u (φ.crossing.symm_apply_eq.1 h)
        refine (D.dartCircle_ne_circleOf_resolveArc_inr c T.lift_state_self w l hl ?_).elim
        rw [hj, D.circleOf_edgeOf, eq_comm, hw,
          ← φ.isIsoVia.dartCircle_dartEquiv_eq_iff, Equiv.apply_symm_apply]
        exact hx
    choose l' hl' using hex
    refine ⟨l' ⟨fun _ => false, fun _ => false⟩, fun T => ?_⟩
    have hl₀ : l' ⟨fun _ => false, fun _ => false⟩ = l' T :=
      Fin.ext ((val_eq_of_dartCircle_eq (hst _) hj' (hl' _)).trans
        (val_eq_of_dartCircle_eq (hst T) hj' (hl' T)).symm)
    rw [hF, ← hT, hl₀, ← hl', ← hd _ (hst T), hj]
    exact (hcar T.lift).2.1 c j
  obtain ⟨ψ, h1, h2, h3⟩ := exists_carries (φ.isIsoVia.resolve c b) F hstate hdart hloop
  refine ⟨ψ, h1, h2, fun S hS => (ψ.carries_iff.1 (h3 _)).trans ?_⟩
  show (φ.carry (S.restrict c b).lift).restrict _ _ = _
  rw [S.lift_restrict hS]

end Published3.Khovanov.CodeIsotopy
