/-
The Khovanov complex of a diagram with a kink: enhanced states and the edges at the kink.
-/
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Lemmas.Khovanov.PlanarCube
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Resolve

/-!
# The Khovanov complex of a diagram with a kink

Let `a` be a crossing of the diagram `D'` such that the `0`-smoothing of `a` is the `1`-smoothing
together with a disjoint circle: `D'.resolve a false = (D'.resolve a true).addLoop`.  Then `D'`
is the diagram `D'.resolve a true` with a kink added at `a`, and the small circle of the kink is
present in the states with the `0`-smoothing at `a`.  This file describes the enhanced states of
`D'` and the matrix of its Khovanov differential in terms of the diagram without the kink.

## Main definitions and results

* `KhovanovB.EnhancedState.cast`: enhanced states of equal diagrams.
* `KhovanovB.EnhancedState.kinkState`: the enhanced state of the diagram without the kink, with a
  circle added, given by an enhanced state of `D'`.
* `KhovanovB.kinkLift`: the enhanced state of `D'` with the `0`-smoothing at the kink given by an
  enhanced state of the diagram without the kink and a label of the small circle.
* `KhovanovB.kink_merge`: the edges of the cube at the kink merge the small circle into another
  circle.
* `KhovanovB.incidence_kink`, `KhovanovB.incidence_kinkLift`, `KhovanovB.incidence_kinkLift_false`:
  the entries of the differential of `D'`.
-/

namespace KhovanovB

open Diagram

section Cast

variable {E F : PD}

/-- An enhanced state of a diagram, as an enhanced state of an equal diagram. -/
def EnhancedState.cast (h : E = F) (S : EnhancedState E) : EnhancedState F :=
  h ▸ S

theorem EnhancedState.cast_cast (h : E = F) (S : EnhancedState E) :
    (S.cast h).cast h.symm = S := by
  subst h
  rfl

theorem EnhancedState.cast_symm_cast (h : E = F) (S : EnhancedState F) :
    (S.cast h.symm).cast h = S := by
  subst h
  rfl

/-- The state does not change. -/
theorem EnhancedState.cast_state (h : E = F) (S : EnhancedState E) :
    HEq (S.cast h).state S.state := by
  subst h
  rfl

/-- The labels of the circles through the darts do not change. -/
theorem EnhancedState.cast_label_dartCircle (h : E = F) (S : EnhancedState E) (d : E.Dart)
    (d' : F.Dart) (hd : HEq d d') :
    (S.cast h).label (F.dartCircle (S.cast h).state d') = S.label (E.dartCircle S.state d) := by
  subst h
  obtain rfl := eq_of_heq hd
  rfl

/-- The labels of the components without crossings do not change. -/
theorem EnhancedState.cast_label_loopCircle (h : E = F) (S : EnhancedState E)
    (l : Fin E.loops) (l' : Fin F.loops) (hl : l.1 = l'.1) :
    (S.cast h).label (F.loopCircle (S.cast h).state l') = S.label (E.loopCircle S.state l) := by
  subst h
  obtain rfl := Fin.ext hl
  rfl

theorem EnhancedState.height_cast (h : E = F) (S : EnhancedState E) :
    (S.cast h).height = S.height := by
  subst h
  rfl

theorem EnhancedState.qDegree_cast (h : E = F) (S : EnhancedState E) :
    (S.cast h).qDegree = S.qDegree := by
  subst h
  rfl

/-- The matrix of the Khovanov differential does not change. -/
theorem incidence_cast (h : E = F) (S T : EnhancedState E) :
    incidence F (S.cast h) (T.cast h) = incidence E S T := by
  subst h
  rfl

/-- The number of circles of a state does not change. -/
theorem numCircles_eq_of_eq (h : E = F) (r : E.State) (r' : F.State) (hr : HEq r r') :
    E.numCircles r = F.numCircles r' := by
  subst h
  obtain rfl := eq_of_heq hr
  rfl

/-- The value of a transported chain. -/
theorem eqRec_apply {R : Type*} (h : E = F) (f : EnhancedState F → R) (S : EnhancedState E) :
    (h ▸ f : EnhancedState E → R) S = f (S.cast h) := by
  subst h
  rfl

end Cast

section Kink

variable {D' : PD} {a : D'.Crossing}

/-- The diagram with the `0`-smoothing at the kink has one component without crossings more than
the diagram with the `1`-smoothing. -/
theorem loops_resolve_of_kink (h : D'.resolve a false = (D'.resolve a true).addLoop) :
    (D'.resolve a false).loops = (D'.resolve a true).loops + 1 :=
  congrArg PD.loops h

/-- The enhanced state of the diagram without the kink, with a circle added, that an enhanced
state of the diagram with the kink gives when the kink is smoothed by `0`.  It is meant for
enhanced states whose state has the value `0` at the crossing of the kink. -/
def EnhancedState.kinkState (h : D'.resolve a false = (D'.resolve a true).addLoop)
    (S : EnhancedState D') : EnhancedState (D'.resolve a true).addLoop :=
  (S.restrict a false).cast h

variable (h : D'.resolve a false = (D'.resolve a true).addLoop)

theorem EnhancedState.kinkState_state (S : EnhancedState D') :
    (S.kinkState h).state = fun k => S.state (PD.skip a k) :=
  eq_of_heq (EnhancedState.cast_state h (S.restrict a false))

/-- The labels of the circles through the darts away from the kink. -/
theorem EnhancedState.kinkState_label_dartCircle {S : EnhancedState D'} (hS : S.state a = false)
    (d : (D'.resolve a true).Dart) :
    (S.kinkState h).label ((D'.resolve a true).addLoop.dartCircle (S.kinkState h).state d) =
      S.label (D'.dartCircle S.state (PD.skip a d.1, d.2)) :=
  (EnhancedState.cast_label_dartCircle h (S.restrict a false) d d HEq.rfl).trans
    (congrArg S.label (resolveCircle_dartCircle hS d))

/-- The labels of the components without crossings. -/
theorem EnhancedState.kinkState_label_loopCircle (S : EnhancedState D')
    (l : Fin ((D'.resolve a true).loops + 1)) (hl : l.1 < (D'.resolve a false).loops) :
    (S.kinkState h).label ((D'.resolve a true).addLoop.loopCircle (S.kinkState h).state l) =
      S.label (resolveCircle D' a false S.state
        ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k)) ⟨l.1, hl⟩)) :=
  EnhancedState.cast_label_loopCircle h (S.restrict a false) ⟨l.1, hl⟩ l rfl

/-- The small circle of an enhanced state with the `0`-smoothing at the kink: the circle that
is the added component of the smoothed diagram. -/
theorem EnhancedState.loopLabel_kinkState (S : EnhancedState D')
    (hl : (D'.resolve a true).loops < (D'.resolve a false).loops) :
    (S.kinkState h).loopLabel =
      S.label (resolveCircle D' a false S.state
        ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k))
          ⟨(D'.resolve a true).loops, hl⟩)) :=
  EnhancedState.kinkState_label_loopCircle h S (Fin.last _) hl

/-- An enhanced state with the `1`-smoothing at the kink restricts to the enhanced state of the
diagram without the kink given by an enhanced state with the `0`-smoothing at the kink exactly
when the two states agree away from the kink and the labels agree on the circles through the
darts away from the kink and on the circles that correspond to the components without crossings
of the diagram without the kink. -/
theorem restrict_eq_removeLoop_kinkState_iff {S T : EnhancedState D'} (hS : S.state a = false)
    (hT : T.state a = true) :
    T.restrict a true = (S.kinkState h).removeLoop ↔
      (∀ k, T.state (PD.skip a k) = S.state (PD.skip a k)) ∧
      (∀ d : (D'.resolve a true).Dart, T.label (D'.dartCircle T.state (PD.skip a d.1, d.2)) =
        S.label (D'.dartCircle S.state (PD.skip a d.1, d.2))) ∧
      ∀ (l : Fin (D'.resolve a true).loops) (hl : l.1 < (D'.resolve a false).loops),
        T.label (resolveCircle D' a true T.state
          ((D'.resolve a true).loopCircle (fun k => T.state (PD.skip a k)) l)) =
        S.label (resolveCircle D' a false S.state
          ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k)) ⟨l.1, hl⟩)) := by
  have hlt : ∀ l : Fin (D'.resolve a true).loops, l.1 < (D'.resolve a false).loops := fun l => by
    rw [loops_resolve_of_kink h]
    exact Nat.lt_succ_of_lt l.2
  refine (EnhancedState.eq_iff_label _ _).trans (and_congr ?_ (and_congr ?_ ?_))
  · have h1 : (S.kinkState h).removeLoop.state = fun k => S.state (PD.skip a k) :=
      EnhancedState.kinkState_state h S
    rw [h1]
    exact funext_iff
  · refine forall_congr' fun d => Eq.congr (congrArg T.label (resolveCircle_dartCircle hT d)) ?_
    exact (EnhancedState.removeLoop_label_dartCircle (S.kinkState h) d).trans
      (EnhancedState.kinkState_label_dartCircle h hS d)
  · constructor
    · intro H l hl
      exact (H l).trans ((EnhancedState.removeLoop_label_loopCircle (S.kinkState h) l).trans
        (EnhancedState.kinkState_label_loopCircle h S l.castSucc hl))
    · intro H l
      exact (H l (hlt l)).trans ((EnhancedState.removeLoop_label_loopCircle (S.kinkState h) l).trans
        (EnhancedState.kinkState_label_loopCircle h S l.castSucc (hlt l))).symm

include h in
/-- **The edge at a kink merges.**  In a planar diagram with a kink at `a`, changing the
smoothing of `a` from `0` to `1` merges the two circles through `a`. -/
theorem kink_merge (hD' : D'.IsPlanar) {s t : D'.State} (hs : s a = false)
    (ht : t = Function.update s a true) :
    D'.dartCircle s (a, 0) ≠ D'.dartCircle s (a, 2) ∧
      D'.dartCircle t (a, 0) = D'.dartCircle t (a, 2) ∧
      ∀ u v : D'.Dart, D'.dartCircle s u = D'.dartCircle s v →
        D'.dartCircle t u = D'.dartCircle t v := by
  subst ht
  have hr : (fun k : (D'.resolve a true).Crossing => Function.update s a true (PD.skip a k)) =
      fun k => s (PD.skip a k) :=
    funext fun k => Function.update_of_ne (PD.skip_ne a k) _ _
  have h1 : Fintype.card (D'.Circle s) =
      (D'.resolve a true).numCircles (fun k => s (PD.skip a k)) + 1 :=
    (D'.card_circle s).trans ((D'.numCircles_resolve_of_eq a false s hs).symm.trans
      (numCircles_eq_of_eq h (fun k => s (PD.skip a k)) (fun k => s (PD.skip a k)) HEq.rfl))
  have h2 : Fintype.card (D'.Circle (Function.update s a true)) =
      (D'.resolve a true).numCircles (fun k => s (PD.skip a k)) :=
    (D'.card_circle _).trans ((D'.numCircles_resolve_of_eq a true (Function.update s a true)
      (Function.update_self a true s)).symm.trans (congrArg (D'.resolve a true).numCircles hr))
  have hne : D'.circleOf s (D'.edgeOf (a, 0)) ≠ D'.circleOf s (D'.edgeOf (a, 2)) := by
    rcases PlanarCube.card_circle_update hD' s a hs with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact h3
    · omega
  obtain ⟨-, h4, h5⟩ := (isMergeSplit_of_isPlanar hD' s a hs).merge hne
  exact ⟨hne, h4, fun u v huv => (h5 (D'.edgeOf u) (D'.edgeOf v)).2 (Or.inl huv)⟩

include h in
/-- **The edge at a kink.**  Let `S` be an enhanced state of a planar diagram with a kink at `a`
that has the `0`-smoothing at `a` and labels the small circle by `1`, and let `T` be an enhanced
state with the `1`-smoothing at `a`.  The entry of the edge map at `a` from `S` to `T` is `1` if
`T` restricts to the enhanced state of the diagram without the kink that `S` gives, and `0`
otherwise. -/
theorem edgeIncidence_kink (hD' : D'.IsPlanar) {S T : EnhancedState D'} (hS : S.state a = false)
    (hT : T.state a = true) (hW : (S.kinkState h).loopLabel = false) :
    edgeIncidence mulCoeff comulCoeff D' a S T =
      if T.restrict a true = (S.kinkState h).removeLoop then 1 else 0 := by
  rw [if_congr (restrict_eq_removeLoop_kinkState_iff h hS hT) rfl rfl]
  by_cases hst : ∀ k, T.state (PD.skip a k) = S.state (PD.skip a k)
  swap
  · rw [if_neg (fun H => hst H.1)]
    unfold edgeIncidence
    rw [if_neg]
    rintro ⟨-, H, -⟩
    exact hst fun k => by rw [H, Function.update_of_ne (PD.skip_ne a k)]
  have ht : T.state = Function.update S.state a true := by
    funext k
    by_cases hk : k = a
    · rw [hk, Function.update_self, hT]
    · rw [Function.update_of_ne hk, ← PD.skip_unskip a k hk, hst]
  obtain ⟨hne, heq, href⟩ := kink_merge h hD' hS ht
  have hlW : (D'.resolve a true).loops < (D'.resolve a false).loops := by
    rw [loops_resolve_of_kink h]
    exact Nat.lt_succ_self _
  have hWl : S.label (resolveCircle D' a false S.state
      ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k))
        ⟨(D'.resolve a true).loops, hlW⟩)) = false :=
    (EnhancedState.loopLabel_kinkState h S hlW).symm.trans hW
  have hWc := resolveCircle_loopCircle_of_not_lt (D := D') (c := a) (e := false) S.state
    ⟨(D'.resolve a true).loops, hlW⟩ (Nat.not_lt.2 (Nat.le_add_right _ _))
  have hinj := resolveCircle_injective (D := D') (c := a) (e := false) hS
  have hsurj := resolveCircle_surjective (D := D') (c := a) (e := false) hS
  obtain ⟨W, hWdef⟩ : ∃ W, W = resolveCircle D' a false S.state
      ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k))
        ⟨(D'.resolve a true).loops, hlW⟩) := ⟨_, rfl⟩
  rw [← hWdef] at hWl hWc
  -- no dart away from the kink lies on the small circle
  have hWd : ∀ d : (D'.resolve a false).Dart,
      D'.dartCircle S.state (PD.skip a d.1, d.2) ≠ W := by
    intro d hd
    exact (D'.resolve a false).dartCircle_ne_loopCircle _ _ _
      (hinj ((resolveCircle_dartCircle hS d).trans (hd.trans hWdef)))
  -- the other circle at the kink
  have hm0 : ∀ b c : Bool, mulCoeff false b c = if c = b then 1 else 0 := by decide
  have hm2 : ∀ b c : Bool, mulCoeff b false c = if c = b then 1 else 0 := by decide
  obtain ⟨z, hzW, hz02, hzt, hm⟩ : ∃ z : D'.Dart, D'.dartCircle S.state z ≠ W ∧
      (∀ C, (C = D'.dartCircle S.state (a, 0) ∨ C = D'.dartCircle S.state (a, 2)) →
        (C = W ∨ C = D'.dartCircle S.state z)) ∧
      D'.dartCircle T.state z = D'.dartCircle T.state (a, 0) ∧
      ∀ b : Bool, mulCoeff (S.label (D'.dartCircle S.state (a, 0)))
        (S.label (D'.dartCircle S.state (a, 2))) b =
          if b = S.label (D'.dartCircle S.state z) then 1 else 0 := by
    rcases hWc with hW0 | hW2
    · refine ⟨(a, 2), fun H => hne (hW0.symm.trans H.symm), fun C hC => ?_, heq.symm,
        fun b => ?_⟩
      · rcases hC with hC | hC
        · exact Or.inl (hC.trans hW0.symm)
        · exact Or.inr hC
      · rw [← hW0, hWl]
        exact hm0 _ _
    · refine ⟨(a, 0), fun H => hne (H.trans hW2), fun C hC => ?_, rfl, fun b => ?_⟩
      · rcases hC with hC | hC
        · exact Or.inr hC
        · exact Or.inl (hC.trans hW2.symm)
      · rw [← hW2, hWl]
        exact hm2 _ _
  -- the darts at the kink lie on the two circles through it
  have hat : ∀ d : D'.Dart, d.1 = a → D'.dartCircle S.state d = D'.dartCircle S.state (a, 0) ∨
      D'.dartCircle S.state d = D'.dartCircle S.state (a, 2) := by
    intro d hd
    rcases D'.eq_of_fst_eq a S.state hd with e | e | e | e
    · exact Or.inl (by rw [e])
    · exact Or.inl (by rw [e, D'.dartCircle_smooth])
    · exact Or.inr (by rw [e])
    · exact Or.inr (by rw [e, D'.dartCircle_smooth])
  -- a circle closed up by the `0`-smoothing, other than the small circle, is the other circle
  have hnew : ∀ (l : Fin (D'.resolve a true).loops) (hl : l.1 < (D'.resolve a false).loops),
      ¬ l.1 < D'.loops →
      resolveCircle D' a false S.state ((D'.resolve a false).loopCircle
        (fun k => S.state (PD.skip a k)) ⟨l.1, hl⟩) = D'.dartCircle S.state z ∧
      resolveCircle D' a true T.state ((D'.resolve a true).loopCircle
        (fun k => T.state (PD.skip a k)) l) = D'.dartCircle T.state (a, 0) := by
    intro l hl hlo
    constructor
    · rcases hz02 _ (resolveCircle_loopCircle_of_not_lt (D := D') (c := a) (e := false) S.state
        ⟨l.1, hl⟩ hlo) with e | e
      · have e2 := hinj (e.trans hWdef)
        have e3 : l.1 = (D'.resolve a true).loops := congrArg Fin.val (Sum.inr.inj e2)
        exact absurd e3 (Nat.ne_of_lt l.2)
      · exact e
    · rcases resolveCircle_loopCircle_of_not_lt (D := D') (c := a) (e := true) T.state l hlo
        with e | e
      · exact e
      · exact e.trans heq.symm
  have hold : ∀ (l : Fin (D'.resolve a true).loops) (hl : l.1 < (D'.resolve a false).loops)
      (hlo : l.1 < D'.loops),
      resolveCircle D' a false S.state ((D'.resolve a false).loopCircle
        (fun k => S.state (PD.skip a k)) ⟨l.1, hl⟩) = D'.loopCircle S.state ⟨l.1, hlo⟩ ∧
      resolveCircle D' a true T.state ((D'.resolve a true).loopCircle
        (fun k => T.state (PD.skip a k)) l) = D'.loopCircle T.state ⟨l.1, hlo⟩ :=
    fun l hl hlo =>
      ⟨resolveCircle_loopCircle_of_lt (D := D') (c := a) (e := false) S.state ⟨l.1, hl⟩ hlo,
        resolveCircle_loopCircle_of_lt (D := D') (c := a) (e := true) T.state l hlo⟩
  have hiff : ((S.state a = false ∧ T.state = Function.update S.state a true ∧
      (∀ d : D'.Dart, D'.dartCircle S.state d ≠ D'.dartCircle S.state (a, 0) →
        D'.dartCircle S.state d ≠ D'.dartCircle S.state (a, 2) →
        T.label (D'.dartCircle T.state d) = S.label (D'.dartCircle S.state d)) ∧
      ∀ l : Fin D'.loops,
        T.label (D'.loopCircle T.state l) = S.label (D'.loopCircle S.state l)) ∧
      T.label (D'.dartCircle T.state (a, 0)) = S.label (D'.dartCircle S.state z)) ↔
      ((∀ k, T.state (PD.skip a k) = S.state (PD.skip a k)) ∧
      (∀ d : (D'.resolve a true).Dart, T.label (D'.dartCircle T.state (PD.skip a d.1, d.2)) =
        S.label (D'.dartCircle S.state (PD.skip a d.1, d.2))) ∧
      ∀ (l : Fin (D'.resolve a true).loops) (hl : l.1 < (D'.resolve a false).loops),
        T.label (resolveCircle D' a true T.state
          ((D'.resolve a true).loopCircle (fun k => T.state (PD.skip a k)) l)) =
        S.label (resolveCircle D' a false S.state
          ((D'.resolve a false).loopCircle (fun k => S.state (PD.skip a k)) ⟨l.1, hl⟩))) := by
    constructor
    · rintro ⟨⟨-, -, C3, C4⟩, hTM⟩
      refine ⟨hst, fun d => ?_, fun l hl => ?_⟩
      · by_cases hu : D'.dartCircle S.state (PD.skip a d.1, d.2) = D'.dartCircle S.state z
        · rw [href _ _ hu, hzt, hTM, hu]
        · refine C3 _ (fun h0 => ?_) (fun h2 => ?_)
          · rcases hz02 _ (Or.inl h0) with e | e
            · exact hWd d e
            · exact hu e
          · rcases hz02 _ (Or.inr h2) with e | e
            · exact hWd d e
            · exact hu e
      · by_cases hlo : l.1 < D'.loops
        · rw [(hold l hl hlo).1, (hold l hl hlo).2]
          exact C4 ⟨l.1, hlo⟩
        · rw [(hnew l hl hlo).1, (hnew l hl hlo).2]
          exact hTM
    · rintro ⟨-, E2, E3⟩
      refine ⟨⟨hS, ht, fun d h0 h2 => ?_, fun l => ?_⟩, ?_⟩
      · have hd : d.1 ≠ a := fun hd => (hat d hd).elim h0 h2
        obtain ⟨u, rfl⟩ := D'.exists_resolveDart_eq a true hd
        exact E2 u
      · have hl1 : l.1 < (D'.resolve a true).loops := lt_of_lt_of_le l.2 (Nat.le_add_right _ _)
        have hl2 : l.1 < (D'.resolve a false).loops := lt_of_lt_of_le l.2 (Nat.le_add_right _ _)
        have key := E3 ⟨l.1, hl1⟩ hl2
        rw [(hold ⟨l.1, hl1⟩ hl2 l.2).1, (hold ⟨l.1, hl1⟩ hl2 l.2).2] at key
        exact key
      · obtain ⟨C, hC⟩ := hsurj (D'.dartCircle S.state z)
        rcases (D'.resolve a false).exists_eq_dartCircle_or_eq_loopCircle _ C with
          ⟨d, rfl⟩ | ⟨l, rfl⟩
        · have e1 : D'.dartCircle S.state (PD.skip a d.1, d.2) = D'.dartCircle S.state z :=
            (resolveCircle_dartCircle hS d).symm.trans hC
          rw [← hzt, ← href _ _ e1, ← e1]
          exact E2 d
        · by_cases hlo : l.1 < D'.loops
          · rw [resolveCircle_loopCircle_of_lt (D := D') (c := a) (e := false) S.state l hlo] at hC
            exact absurd hC.symm (D'.dartCircle_ne_loopCircle _ _ _)
          · have hl1 : l.1 < (D'.resolve a true).loops := by
              have h3 : l.1 < (D'.resolve a true).loops + 1 := by
                rw [← loops_resolve_of_kink h]
                exact l.2
              rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
              · exact h4
              · exfalso
                apply hzW
                rw [← hC, hWdef]
                exact congrArg _ (congrArg _ (Fin.ext h4))
            have key := E3 ⟨l.1, hl1⟩ l.2
            rw [(hnew ⟨l.1, hl1⟩ l.2 hlo).2] at key
            exact key.trans (congrArg S.label hC)
  unfold edgeIncidence
  by_cases hA : S.state a = false ∧ T.state = Function.update S.state a true ∧
      (∀ d : D'.Dart, D'.dartCircle S.state d ≠ D'.dartCircle S.state (a, 0) →
        D'.dartCircle S.state d ≠ D'.dartCircle S.state (a, 2) →
        T.label (D'.dartCircle T.state d) = S.label (D'.dartCircle S.state d)) ∧
      ∀ l : Fin D'.loops,
        T.label (D'.loopCircle T.state l) = S.label (D'.loopCircle S.state l)
  · rw [if_pos hA, if_pos ⟨hne, heq⟩, hm]
    exact if_congr ⟨fun H => hiff.1 ⟨hA, H⟩, fun H => (hiff.2 H).2⟩ rfl rfl
  · rw [if_neg hA, if_neg (fun H => hA (hiff.2 H).1)]

include h in
/-- **The differential at a kink.**  Let `a` be the last crossing of a planar diagram, with a
kink at `a`.  Let `S` be an enhanced state that has the `0`-smoothing at `a` and labels the small
circle by `1`, and let `T` be an enhanced state with the `1`-smoothing at `a`.  The entry of the
Khovanov differential from `S` to `T` is the sign `-1` to the number of `1`-smoothings of `S` if
`T` restricts to the enhanced state of the diagram without the kink that `S` gives, and `0`
otherwise. -/
theorem incidence_kink (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a) {S T : EnhancedState D'}
    (hS : S.state a = false) (hT : T.state a = true)
    (hW : (S.kinkState h).loopLabel = false) :
    incidence D' S T =
      if T.restrict a true = (S.kinkState h).removeLoop then
        (-1) ^ (Finset.univ.filter fun k => (S.kinkState h).removeLoop.state k = true).card
      else 0 := by
  have hsign : edgeSign S.state a =
      (-1) ^ (Finset.univ.filter fun k => (S.kinkState h).removeLoop.state k = true).card :=
    (edgeSign_self_of_last a ha S.state (fun k => S.state (PD.skip a k)) (fun _ => rfl)).trans
      (congrArg (fun f : Fin (D'.numCrossings - 1) → Bool =>
        (-1 : ℤ) ^ (Finset.univ.filter fun k => f k = true).card)
        (EnhancedState.kinkState_state h S).symm)
  unfold incidence cubeIncidence
  rw [Finset.sum_eq_single a, edgeIncidence_kink h hD' hS hT hW, hsign]
  · by_cases hB : T.restrict a true = (S.kinkState h).removeLoop
    · rw [if_pos hB, if_pos hB, mul_one]
    · rw [if_neg hB, if_neg hB, mul_zero]
  · intro c _ hc
    unfold edgeIncidence
    rw [if_neg, mul_zero]
    rintro ⟨-, H, -⟩
    have h1 := congrFun H a
    rw [Function.update_of_ne (Ne.symm hc), hS, hT] at h1
    exact Bool.noConfusion h1
  · intro h1
    exact absurd (Finset.mem_univ a) h1

/-- The enhanced state of the diagram with the kink that has the `0`-smoothing at the kink, gives
the enhanced state `y` of the diagram without the kink and labels the small circle by `ℓ`. -/
noncomputable def kinkLift (y : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    EnhancedState D' :=
  EnhancedState.lift (c := a) (e := false) ((y.addLoop ℓ).cast h.symm)

theorem kinkLift_state_self (y : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    (kinkLift h y ℓ).state a = false :=
  EnhancedState.lift_state_self _

theorem kinkState_kinkLift (y : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    (kinkLift h y ℓ).kinkState h = y.addLoop ℓ :=
  (congrArg (EnhancedState.cast h) (EnhancedState.restrict_lift _)).trans
    (EnhancedState.cast_symm_cast h _)

/-- Every enhanced state with the `0`-smoothing at the kink is of the form `kinkLift h y ℓ`. -/
theorem kinkLift_kinkState {S : EnhancedState D'} (hS : S.state a = false) :
    kinkLift h (S.kinkState h).removeLoop (S.kinkState h).loopLabel = S := by
  unfold kinkLift
  rw [EnhancedState.addLoop_removeLoop]
  exact (congrArg (EnhancedState.lift (c := a) (e := false))
    (EnhancedState.cast_cast h (S.restrict a false))).trans (S.lift_restrict hS)

theorem exists_eq_kinkLift {S : EnhancedState D'} (hS : S.state a = false) :
    ∃ y ℓ, S = kinkLift h y ℓ :=
  ⟨_, _, (kinkLift_kinkState h hS).symm⟩

/-- The height of `kinkLift h y ℓ` is the height of `y`. -/
theorem height_kinkLift (y : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    (kinkLift h y ℓ).height = y.height := by
  unfold kinkLift
  rw [EnhancedState.height_lift, EnhancedState.height_cast, if_neg Bool.false_ne_true, add_zero]
  rfl

/-- The degree of `kinkLift h y ℓ`: one more than the degree of `y` if the small circle is
labelled `1`, and one less if it is labelled `x`. -/
theorem qDegree_kinkLift (y : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    (kinkLift h y ℓ).qDegree = y.qDegree + if ℓ = true then -1 else 1 := by
  unfold kinkLift
  rw [EnhancedState.qDegree_lift, EnhancedState.qDegree_cast, if_neg Bool.false_ne_true,
    add_zero, EnhancedState.qDegree_eq_removeLoop, EnhancedState.removeLoop_addLoop,
    EnhancedState.loopLabel_addLoop]

/-- **The differential on the enhanced states with the `0`-smoothing at a kink.**  Between two of
them with the same label of the small circle the entry of the differential is that of the
diagram without the kink, and between two with different labels it vanishes. -/
theorem incidence_kinkLift (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a)
    (x y : EnhancedState (D'.resolve a true)) (ℓ ℓ' : Bool) :
    incidence D' (kinkLift h x ℓ) (kinkLift h y ℓ') =
      if ℓ' = ℓ then incidence (D'.resolve a true) x y else 0 := by
  unfold kinkLift
  rw [(EnhancedState.isResolveLift_lift _).incidence_eq_of_last (isMergeSplit_of_isPlanar hD') ha
    (EnhancedState.isResolveLift_lift _), ← incidence_cast h, EnhancedState.cast_symm_cast,
    EnhancedState.cast_symm_cast, incidence_addLoop, EnhancedState.loopLabel_addLoop,
    EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop,
    EnhancedState.removeLoop_addLoop]

/-- The entry of the differential from `kinkLift h x false` to an enhanced state with the
`1`-smoothing at the kink. -/
theorem incidence_kinkLift_false (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a)
    (x : EnhancedState (D'.resolve a true)) {T : EnhancedState D'} (hT : T.state a = true) :
    incidence D' (kinkLift h x false) T =
      if T.restrict a true = x then
        (-1) ^ (Finset.univ.filter fun k => x.state k = true).card
      else 0 := by
  have key := incidence_kink h hD' ha (kinkLift_state_self h x false) hT
    (by rw [kinkState_kinkLift, EnhancedState.loopLabel_addLoop])
  rw [kinkState_kinkLift, EnhancedState.removeLoop_addLoop] at key
  exact key

end Kink

end KhovanovB
