import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The cube of a smoothed diagram is a face of the cube of the diagram

Let `D` be a diagram code, `c` a crossing and `e` one of its two smoothings.  The states of the
diagram `D.resolve c e` are the states of `D` with the value `e` at `c`, and the circles of a
state of `D.resolve c e` are the circles of the corresponding state of `D`.  In the language of
`Canon.Lemmas.Khovanov.CubeFace`: the cube of circles of `D.resolve c e` is a face of the cube of
circles of `D`, without spectator circle.

## Main definitions and results

* `Diagram.PD.insertState`: the state of `D` with value `e` at `c` that restricts to a given
  state of `D.resolve c e`.
* `Diagram.PD.resolveArc`: an arc of `D` on the circle that contains a given arc of
  `D.resolve c e`.
* `Diagram.PD.isFace_resolve`: the face property.
-/

namespace Diagram

namespace PD

open Function

variable (D : PD) (c : D.Crossing) (e : Bool)

/-- The state of `D` that has the value `e` at the crossing `c` and whose values at the other
crossings are those of the state `t` of the diagram smoothed at `c`. -/
def insertState (t : (D.resolve c e).State) : D.State :=
  fun k => if h : k = c then e else t (unskip c k h)

theorem insertState_self (t : (D.resolve c e).State) : D.insertState c e t c = e :=
  dif_pos rfl

theorem insertState_skip (t : (D.resolve c e).State) (k : (D.resolve c e).Crossing) :
    D.insertState c e t (skip c k) = t k := by
  unfold insertState
  rw [dif_neg (skip_ne c k)]
  exact congrArg t (unskip_skip c k)

theorem insertState_comp_skip (t : (D.resolve c e).State) :
    (fun i => D.insertState c e t (skip c i)) = t :=
  funext (D.insertState_skip c e t)

theorem insertState_update (t : (D.resolve c e).State) (k : (D.resolve c e).Crossing) (b : Bool) :
    D.insertState c e (update t k b) = update (D.insertState c e t) (skip c k) b := by
  funext k'
  by_cases h : k' = c
  · rw [h, insertState_self, update_of_ne (skip_ne c k).symm, insertState_self]
  · obtain ⟨k'', rfl⟩ : ∃ k'', skip c k'' = k' := ⟨unskip c k' h, skip_unskip c k' h⟩
    refine (D.insertState_skip c e (update t k b) k'').trans ?_
    by_cases hk : k'' = k
    · subst hk
      exact (update_self k'' b t).trans (update_self (skip c k'') b (D.insertState c e t)).symm
    · exact (update_of_ne hk b t).trans ((D.insertState_skip c e t k'').symm.trans
        (update_of_ne (fun h' => hk (skip_injective c h')) b (D.insertState c e t)).symm)

/-- A crossing of `D` that is not of the form `skip c k` is `c`. -/
theorem eq_of_forall_skip_ne {k' : D.Crossing} (h : ∀ k, skip c k ≠ k') : k' = c := by
  by_contra hne
  exact h (unskip c k' hne) (skip_unskip c k' hne)

/-- An arc of `D` on the circle that contains a given arc of the diagram smoothed at `c`: for an
arc between crossings, the arc of `D` at one of its ends; for a component without crossings of
`D`, the same component; and for a circle closed up by the smoothing, the arc of `D` at the dart
`0` or at the dart `2` of `c`. -/
noncomputable def resolveArc (x : (D.resolve c e).Edge) : D.Edge :=
  Sum.elim (fun q : Quotient (D.resolve c e).edgeSetoid => D.edgeOf (D.resolveDart c e q.out))
    (fun l : Fin (D.resolve c e).loops =>
      if h : l.1 < D.loops then Sum.inr ⟨l.1, h⟩
      else if l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) then D.edgeOf (c, 0)
      else D.edgeOf (c, 2)) x

theorem resolveArc_inr_of_lt (l : Fin (D.resolve c e).loops) (h : l.1 < D.loops) :
    D.resolveArc c e (Sum.inr l) = Sum.inr ⟨l.1, h⟩ :=
  dif_pos h

variable {e} {s : D.State}

/-- The arc of `D` chosen for an arc of the smoothed diagram lies on the circle through the dart
of `D` that any of its ends comes from. -/
theorem circleOf_resolveArc_edgeOf (hs : s c = e) (u : (D.resolve c e).Dart) :
    D.circleOf s (D.resolveArc c e ((D.resolve c e).edgeOf u)) =
      D.dartCircle s (D.resolveDart c e u) := by
  have h1 : (D.resolve c e).edgeSetoid.r
      (Quotient.mk (D.resolve c e).edgeSetoid u).out u :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (D.resolve c e).edgeSetoid u))
  have h2 : (D.resolve c e).dartCircle (fun i => s (skip c i))
      (Quotient.mk (D.resolve c e).edgeSetoid u).out =
      (D.resolve c e).dartCircle (fun i => s (skip c i)) u := by
    rcases h1 with h | h
    · exact congrArg _ h.symm
    · exact ((congrArg _ h).trans (dartCircle_edge _ _ _)).symm
  exact (D.dartCircle_eq_iff s _ _).2 ((D.circleRel_resolve_iff c e hs _ _).1
    (((D.resolve c e).dartCircle_eq_iff _ _ _).1 h2))

/-- A dart circle is not a component without crossings. -/
theorem dartCircle_ne_inr (s : D.State) (d : D.Dart) (i : Fin D.loops) :
    D.dartCircle s d ≠ Sum.inr i :=
  Sum.inl_ne_inr

/-- The circle through the dart `0` of `c` passes through no dart of another crossing when the
arc at that dart ends at its partner in the smoothing. -/
theorem dartCircle_ne_zero_of_edge (hs : s c = e)
    (h : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)) (u : (D.resolve c e).Dart) :
    D.dartCircle s (D.resolveDart c e u) ≠ D.dartCircle s (c, 0) := by
  intro h'
  rw [D.smooth_eq_of_apply_eq c e hs 0] at h
  have h1 := (circleRel_iff_linked (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (fun d => D.smooth_involutive s d) _ _).1 ((D.dartCircle_eq_iff s _ _).1 h'.symm)
  rcases (D.linked_zero_iff_of_edge c s h _).1 h1 with h2 | h2
  · exact D.resolveDart_fst_ne c e u (congrArg Prod.fst h2)
  · exact D.resolveDart_fst_ne c e u ((congrArg Prod.fst h2).trans (D.smooth_fst s (c, 0)))

/-- The circle through the dart `2` of `c` passes through no dart of another crossing when it is
closed up by the smoothing. -/
theorem dartCircle_ne_two_of_detach (hs : s c = e)
    (h : detach D.edge (c, 0) (D.smooth (fun _ => e) (c, 0)) (c, 2) =
      D.smooth (fun _ => e) (c, 2)) (u : (D.resolve c e).Dart) :
    D.dartCircle s (D.resolveDart c e u) ≠ D.dartCircle s (c, 2) := by
  intro h'
  rw [D.smooth_eq_of_apply_eq c e hs 0, D.smooth_eq_of_apply_eq c e hs 2] at h
  have h1 := (circleRel_iff_linked (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (fun d => D.smooth_involutive s d) _ _).1 ((D.dartCircle_eq_iff s _ _).1 h'.symm)
  exact D.not_linked_two_of_detach c s h (D.resolveDart_fst_ne c e u) h1

/-- The two circles closed up at `c` are different. -/
theorem dartCircle_zero_ne_two_of_edge (hs : s c = e)
    (h : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)) :
    D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := by
  intro h'
  rw [D.smooth_eq_of_apply_eq c e hs 0] at h
  exact D.not_linked_zero_two_of_edge c s h
    ((circleRel_iff_linked (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (fun d => D.smooth_involutive s d) _ _).1 ((D.dartCircle_eq_iff s _ _).1 h'))

/-- The circle of `D` chosen for a circle closed up by the smoothing: it is the circle through the
dart `0` of `c`, closed up, or the circle through the dart `2`, closed up. -/
theorem circleOf_resolveArc_inr (l : Fin (D.resolve c e).loops) (hl : ¬ l.1 < D.loops) :
    (D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) ∧ l.1 = D.loops ∧
        D.circleOf s (D.resolveArc c e (Sum.inr l)) = D.dartCircle s (c, 0)) ∨
      (detach D.edge (c, 0) (D.smooth (fun _ => e) (c, 0)) (c, 2) =
          D.smooth (fun _ => e) (c, 2) ∧
        (D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) → l.1 = D.loops + 1) ∧
        D.circleOf s (D.resolveArc c e (Sum.inr l)) = D.dartCircle s (c, 2)) := by
  have hl2 : l.1 < D.loops + D.resolveLoops c e := l.2
  rw [D.resolveLoops_eq_detach c e] at hl2
  by_cases h1 : l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
  · left
    refine ⟨h1.2, h1.1, ?_⟩
    have h3 : D.resolveArc c e (Sum.inr l) = D.edgeOf (c, 0) :=
      (dif_neg hl).trans (if_pos h1)
    rw [h3, circleOf_edgeOf]
  · right
    have h3 : D.resolveArc c e (Sum.inr l) = D.edgeOf (c, 2) :=
      (dif_neg hl).trans (if_neg h1)
    rw [h3, circleOf_edgeOf]
    refine ⟨?_, ?_, rfl⟩
    · by_contra h2
      rw [if_neg h2, add_zero] at hl2
      by_cases h0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
      · rw [if_pos h0] at hl2
        exact h1 ⟨by omega, h0⟩
      · rw [if_neg h0] at hl2
        omega
    · intro h0
      have h4 : l.1 ≠ D.loops := fun h => h1 ⟨h, h0⟩
      split_ifs at hl2 <;> omega

/-- A circle closed up by the smoothing passes through no dart of another crossing. -/
theorem dartCircle_ne_circleOf_resolveArc_inr (hs : s c = e) (u : (D.resolve c e).Dart)
    (l : Fin (D.resolve c e).loops) (hl : ¬ l.1 < D.loops) :
    D.dartCircle s (D.resolveDart c e u) ≠ D.circleOf s (D.resolveArc c e (Sum.inr l)) := by
  rcases D.circleOf_resolveArc_inr c (s := s) l hl with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
  · rw [h2]
    exact D.dartCircle_ne_zero_of_edge c hs h1 u
  · rw [h2]
    exact D.dartCircle_ne_two_of_detach c hs h1 u

/-- Different circles closed up by the smoothing are different circles of `D`. -/
theorem circleOf_resolveArc_inr_injective (hs : s c = e) (l l' : Fin (D.resolve c e).loops)
    (hl : ¬ l.1 < D.loops) (hl' : ¬ l'.1 < D.loops)
    (h : D.circleOf s (D.resolveArc c e (Sum.inr l)) =
      D.circleOf s (D.resolveArc c e (Sum.inr l'))) : l = l' := by
  apply Fin.ext
  rcases D.circleOf_resolveArc_inr c (s := s) l hl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases D.circleOf_resolveArc_inr c (s := s) l' hl' with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · rw [h2, k2]
  · rw [h3, k3] at h
    exact absurd h (D.dartCircle_zero_ne_two_of_edge c hs h1)
  · rw [h3, k3] at h
    exact absurd h.symm (D.dartCircle_zero_ne_two_of_edge c hs k1)
  · have hl2 : l.1 < D.loops + D.resolveLoops c e := l.2
    have hl2' : l'.1 < D.loops + D.resolveLoops c e := l'.2
    rw [D.resolveLoops_eq_detach c e] at hl2 hl2'
    by_cases h0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
    · rw [h2 h0, k2 h0]
    · rw [if_neg h0, if_pos h1] at hl2 hl2'
      omega

/-- Every circle of `D` in a state with value `e` at `c` contains the arc chosen for some arc of
the smoothed diagram. -/
theorem exists_circleOf_resolveArc_eq (hs : s c = e) (x' : D.Edge) :
    ∃ x, D.circleOf s x' = D.circleOf s (D.resolveArc c e x) := by
  have hdart : ∀ u : (D.resolve c e).Dart, ∃ x, D.dartCircle s (D.resolveDart c e u) =
      D.circleOf s (D.resolveArc c e x) := fun u =>
    ⟨(D.resolve c e).edgeOf u, (D.circleOf_resolveArc_edgeOf c hs u).symm⟩
  have hoff : ∀ d : D.Dart, d.1 ≠ c → ∃ x, D.dartCircle s d =
      D.circleOf s (D.resolveArc c e x) := by
    intro d hd
    obtain ⟨u, rfl⟩ := D.exists_resolveDart_eq c e hd
    exact hdart u
  have hlink : ∀ {d d' : D.Dart}, Linked D.edge (D.smooth s) d d' →
      D.dartCircle s d = D.dartCircle s d' := fun h =>
    (D.dartCircle_eq_iff s _ _).2 ((circleRel_iff_linked (e := D.edgePerm)
      (a := D.smoothPerm s) D.edge_edge (fun d => D.smooth_involutive s d) _ _).2 h)
  have hloops : D.loops + D.resolveLoops c e = (D.resolve c e).loops := rfl
  have h2 : ∃ x, D.dartCircle s (c, 2) = D.circleOf s (D.resolveArc c e x) := by
    by_cases hc2 : detach D.edge (c, 0) (D.smooth (fun _ => e) (c, 0)) (c, 2) =
        D.smooth (fun _ => e) (c, 2)
    · by_cases hc0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
      · have hlt : D.loops + 1 < (D.resolve c e).loops := by
          rw [← hloops]
          rw [D.resolveLoops_eq_detach c e]
          rw [if_pos hc0, if_pos hc2]
          omega
        refine ⟨Sum.inr ⟨D.loops + 1, hlt⟩, ?_⟩
        have h3 : D.resolveArc c e (Sum.inr ⟨D.loops + 1, hlt⟩) = D.edgeOf (c, 2) :=
          (dif_neg (by simp)).trans (if_neg (by simp))
        rw [h3, circleOf_edgeOf]
      · have hlt : D.loops < (D.resolve c e).loops := by
          rw [← hloops]
          rw [D.resolveLoops_eq_detach c e]
          rw [if_neg hc0, if_pos hc2]
          omega
        refine ⟨Sum.inr ⟨D.loops, hlt⟩, ?_⟩
        have h3 : D.resolveArc c e (Sum.inr ⟨D.loops, hlt⟩) = D.edgeOf (c, 2) :=
          (dif_neg (by simp)).trans (if_neg (fun h => hc0 h.2))
        rw [h3, circleOf_edgeOf]
    · rw [D.smooth_eq_of_apply_eq c e hs 0, D.smooth_eq_of_apply_eq c e hs 2] at hc2
      obtain ⟨u, hu, hlu⟩ := D.exists_linked_two c s hc2
      rw [hlink hlu]
      exact hoff u hu
  have h0 : ∃ x, D.dartCircle s (c, 0) = D.circleOf s (D.resolveArc c e x) := by
    by_cases hc0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
    · have hlt : D.loops < (D.resolve c e).loops := by
        rw [← hloops]
        rw [D.resolveLoops_eq_detach c e]
        rw [if_pos hc0]
        omega
      refine ⟨Sum.inr ⟨D.loops, hlt⟩, ?_⟩
      have h3 : D.resolveArc c e (Sum.inr ⟨D.loops, hlt⟩) = D.edgeOf (c, 0) :=
        (dif_neg (by simp)).trans (if_pos ⟨rfl, hc0⟩)
      rw [h3, circleOf_edgeOf]
    · rw [D.smooth_eq_of_apply_eq c e hs 0] at hc0
      rcases D.exists_linked_zero c s hc0 with ⟨u, hu, hlu⟩ | hl
      · rw [hlink hlu]
        exact hoff u hu
      · rw [hlink hl]
        exact h2
  refine D.edge_cases (motive := fun x' => ∃ x, D.circleOf s x' =
    D.circleOf s (D.resolveArc c e x)) (fun d => ?_) (fun i => ?_) x'
  · rw [circleOf_edgeOf]
    by_cases hd : d.1 = c
    · rcases D.eq_of_fst_eq c s hd with h | h | h | h
      · rw [h]
        exact h0
      · rw [h, dartCircle_smooth]
        exact h0
      · rw [h]
        exact h2
      · rw [h, dartCircle_smooth]
        exact h2
    · exact hoff d hd
  · have hlt : i.1 < (D.resolve c e).loops := by
      rw [← hloops]
      exact lt_of_lt_of_le i.2 (Nat.le_add_right _ _)
    refine ⟨Sum.inr ⟨i.1, hlt⟩, ?_⟩
    rw [D.resolveArc_inr_of_lt c e ⟨i.1, hlt⟩ i.2]

/-- Two arcs of the smoothed diagram lie on one circle of the restriction of a state `s` of `D`
exactly when the arcs of `D` chosen for them lie on one circle of `s`. -/
theorem circleOf_resolveArc_eq_iff (hs : s c = e) (x y : (D.resolve c e).Edge) :
    D.circleOf s (D.resolveArc c e x) = D.circleOf s (D.resolveArc c e y) ↔
      (D.resolve c e).circleOf (fun i => s (skip c i)) x =
        (D.resolve c e).circleOf (fun i => s (skip c i)) y := by
  have hdd : ∀ u v : (D.resolve c e).Dart,
      D.circleOf s (D.resolveArc c e ((D.resolve c e).edgeOf u)) =
          D.circleOf s (D.resolveArc c e ((D.resolve c e).edgeOf v)) ↔
        (D.resolve c e).circleOf (fun i => s (skip c i)) ((D.resolve c e).edgeOf u) =
          (D.resolve c e).circleOf (fun i => s (skip c i)) ((D.resolve c e).edgeOf v) := by
    intro u v
    rw [D.circleOf_resolveArc_edgeOf c hs, D.circleOf_resolveArc_edgeOf c hs, circleOf_edgeOf,
      circleOf_edgeOf, dartCircle_eq_iff, dartCircle_eq_iff]
    exact (D.circleRel_resolve_iff c e hs u v).symm
  have hdl : ∀ (u : (D.resolve c e).Dart) (l : Fin (D.resolve c e).loops),
      ¬ D.circleOf s (D.resolveArc c e ((D.resolve c e).edgeOf u)) =
        D.circleOf s (D.resolveArc c e (Sum.inr l)) := by
    intro u l
    rw [D.circleOf_resolveArc_edgeOf c hs]
    by_cases hl : l.1 < D.loops
    · rw [D.resolveArc_inr_of_lt c e l hl, circleOf_inr]
      exact D.dartCircle_ne_inr s _ _
    · exact D.dartCircle_ne_circleOf_resolveArc_inr c hs u l hl
  have hdl' : ∀ (u : (D.resolve c e).Dart) (l : Fin (D.resolve c e).loops),
      ¬ (D.resolve c e).circleOf (fun i => s (skip c i)) ((D.resolve c e).edgeOf u) =
        (D.resolve c e).circleOf (fun i => s (skip c i)) (Sum.inr l) := by
    intro u l
    rw [circleOf_edgeOf, circleOf_inr]
    exact (D.resolve c e).dartCircle_ne_inr _ _ _
  have hll : ∀ l l' : Fin (D.resolve c e).loops,
      D.circleOf s (D.resolveArc c e (Sum.inr l)) =
          D.circleOf s (D.resolveArc c e (Sum.inr l')) ↔ l = l' := by
    intro l l'
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    by_cases hl : l.1 < D.loops
    · by_cases hl' : l'.1 < D.loops
      · rw [D.resolveArc_inr_of_lt c e l hl, D.resolveArc_inr_of_lt c e l' hl', circleOf_inr,
          circleOf_inr] at h
        exact Fin.ext (Fin.mk.inj (Sum.inr_injective h))
      · rw [D.resolveArc_inr_of_lt c e l hl, circleOf_inr] at h
        rcases D.circleOf_resolveArc_inr c (s := s) l' hl' with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
        · rw [h3] at h
          exact absurd h.symm (D.dartCircle_ne_inr s _ _)
        · rw [h3] at h
          exact absurd h.symm (D.dartCircle_ne_inr s _ _)
    · by_cases hl' : l'.1 < D.loops
      · rw [D.resolveArc_inr_of_lt c e l' hl', circleOf_inr] at h
        rcases D.circleOf_resolveArc_inr c (s := s) l hl with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
        · rw [h3] at h
          exact absurd h (D.dartCircle_ne_inr s _ _)
        · rw [h3] at h
          exact absurd h (D.dartCircle_ne_inr s _ _)
      · exact D.circleOf_resolveArc_inr_injective c hs l l' hl hl' h
  refine (D.resolve c e).edge_cases (motive := fun x =>
    D.circleOf s (D.resolveArc c e x) = D.circleOf s (D.resolveArc c e y) ↔
      (D.resolve c e).circleOf (fun i => s (skip c i)) x =
        (D.resolve c e).circleOf (fun i => s (skip c i)) y) (fun u => ?_) (fun l => ?_) x
  · refine (D.resolve c e).edge_cases (motive := fun y =>
      D.circleOf s (D.resolveArc c e ((D.resolve c e).edgeOf u)) =
          D.circleOf s (D.resolveArc c e y) ↔
        (D.resolve c e).circleOf (fun i => s (skip c i)) ((D.resolve c e).edgeOf u) =
          (D.resolve c e).circleOf (fun i => s (skip c i)) y) (fun v => hdd u v) (fun l' => ?_) y
    exact iff_of_false (hdl u l') (hdl' u l')
  · refine (D.resolve c e).edge_cases (motive := fun y =>
      D.circleOf s (D.resolveArc c e (Sum.inr l)) = D.circleOf s (D.resolveArc c e y) ↔
        (D.resolve c e).circleOf (fun i => s (skip c i)) (Sum.inr l) =
          (D.resolve c e).circleOf (fun i => s (skip c i)) y) (fun v => ?_) (fun l' => ?_) y
    · exact iff_of_false (fun h => hdl v l h.symm) (fun h => hdl' v l h.symm)
    · rw [hll, circleOf_inr, circleOf_inr]
      exact ⟨fun h => by rw [h], fun h => Sum.inr_injective h⟩

variable (e)

/-- The cube of circles of the diagram smoothed at `c` is a face of the cube of circles of `D`:
its states are the states of `D` with the value `e` at `c`, and its circles are the circles of
these states; there is no spectator circle. -/
theorem isFace_resolve :
    KhovanovB.CubeFace.IsFace (fun s => (D.resolve c e).circleOf s)
      (fun k => (D.resolve c e).edgeOf (k, 0)) (fun k => (D.resolve c e).edgeOf (k, 2))
      (fun s => D.circleOf s) (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (skip c) (D.insertState c e) (D.resolveArc c e) ∅ where
  surj s := (D.resolve c e).circleOf_surjective s
  surj' t := D.circleOf_surjective _
  inj := skip_injective c
  ext_apply := D.insertState_skip c e
  ext_update := D.insertState_update c e
  ext_off s t c' h := by
    rw [D.eq_of_forall_skip_ne c h, insertState_self, insertState_self]
  iff t x y := by
    have key : ∀ t' : (D.resolve c e).State, t' = t →
        (D.circleOf (D.insertState c e t) (D.resolveArc c e x) =
            D.circleOf (D.insertState c e t) (D.resolveArc c e y) ↔
          (D.resolve c e).circleOf t' x = (D.resolve c e).circleOf t' y) →
        (D.circleOf (D.insertState c e t) (D.resolveArc c e x) =
            D.circleOf (D.insertState c e t) (D.resolveArc c e y) ↔
          (D.resolve c e).circleOf t x = (D.resolve c e).circleOf t y) := by
      intro t' ht' h
      subst ht'
      exact h
    exact key _ (D.insertState_comp_skip c e t)
      (D.circleOf_resolveArc_eq_iff c (D.insertState_self c e t) x y)
  cover t x' _ := D.exists_circleOf_resolveArc_eq c (D.insertState_self c e t) x'
  spect _ w hw := absurd hw (Set.notMem_empty w)
  notMem x := Set.notMem_empty _
  marked t k := Or.inl
    ⟨(D.circleOf_resolveArc_edgeOf c (D.insertState_self c e t) (k, 0)).symm,
      (D.circleOf_resolveArc_edgeOf c (D.insertState_self c e t) (k, 2)).symm⟩

end PD

end Diagram
