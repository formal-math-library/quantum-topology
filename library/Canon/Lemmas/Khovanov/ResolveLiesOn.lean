/-
The arc of a smoothed diagram on which an arc of the diagram lies.
-/
import Canon.Lemmas.Khovanov.ResolveFace
import Canon.Lemmas.Khovanov.Resolution

/-!
# Arcs of a diagram on the arcs of a smoothing

Let `c` be a crossing of the diagram `D`.  Every arc of the diagram `D.resolve c e` is made of
arcs of `D`, joined through the smoothing of `c`.  This file records that relation in the form
in which the labels of enhanced states use it: the arc `z` of `D` *lies on* the arc `e'` of the
smoothed diagram when, in every state of `D` with the value `e` at `c`, it lies on the circle of
the arc of `D` chosen for `e'` (`Diagram.PD.LiesOn`).  Every arc of `D` lies on some arc of the
smoothed diagram (`Diagram.PD.exists_liesOn_resolve`), and the lift of an enhanced state of the smoothed
diagram gives an arc of `D` the colour of the arc on which it lies
(`KhovanovB.EnhancedState.lift_label_of_liesOn`).  The arcs of `D` that end at `c` lie on the arcs
of the smoothed diagram that pass through the smoothing (`Diagram.PD.MeetsSmoothing`), and each
of these carries one of the two arcs of the smoothing.
-/

namespace Diagram.PD

variable (D : PD) (c : D.Crossing) (e : Bool)

/-- The arc `z` of `D` lies on the arc `e'` of the diagram smoothed at `c`: in every state of
`D` with the value `e` at `c` it lies on the circle that contains the arc of `D` chosen for
`e'`. -/
def LiesOn (z : D.Edge) (e' : (D.resolve c e).Edge) : Prop :=
  ∀ s : D.State, s c = e → D.circleOf s z = D.circleOf s (D.resolveArc c e e')

/-- The arc of `D` at a dart away from `c` lies on the arc of the smoothed diagram at that
dart. -/
theorem liesOn_edgeOf_resolveDart (u : (D.resolve c e).Dart) :
    D.LiesOn c e (D.edgeOf (D.resolveDart c e u)) ((D.resolve c e).edgeOf u) :=
  fun _ hs => (D.circleOf_resolveArc_edgeOf c hs u).symm

/-- A component without crossings of `D` is the same component of the smoothed diagram. -/
theorem liesOn_inr (i : Fin D.loops) (h : i.1 < (D.resolve c e).loops) :
    D.LiesOn c e (Sum.inr i) (Sum.inr ⟨i.1, h⟩) := fun s _ => by
  rw [D.resolveArc_inr_of_lt c e ⟨i.1, h⟩ i.2]

/-- The arc of `D` chosen for an arc of the smoothed diagram lies on it. -/
theorem liesOn_resolveArc (e' : (D.resolve c e).Edge) : D.LiesOn c e (D.resolveArc c e e') e' :=
  fun _ _ => rfl

/-- The arc `e'` of the diagram smoothed at `c` passes through the smoothing: one of its ends is
joined to `c` by an arc of `D`, or it is one of the circles that the smoothing closes up. -/
def MeetsSmoothing (e' : (D.resolve c e).Edge) : Prop :=
  (∃ u : (D.resolve c e).Dart, (D.edge (D.resolveDart c e u)).1 = c ∧
      e' = (D.resolve c e).edgeOf u) ∨
    ∃ l : Fin (D.resolve c e).loops, D.loops ≤ l.1 ∧ e' = Sum.inr l

variable {D c e}

/-- A dart away from `c` lies, in every state, on the circle of the arc chosen for an arc of the
smoothed diagram. -/
theorem exists_dartCircle_eq_of_fst_ne {d : D.Dart} (hd : d.1 ≠ c) :
    ∃ e' : (D.resolve c e).Edge, ∀ s : D.State, s c = e →
      D.dartCircle s d = D.circleOf s (D.resolveArc c e e') := by
  obtain ⟨u, rfl⟩ := D.exists_resolveDart_eq c e hd
  exact ⟨(D.resolve c e).edgeOf u, fun s hs => (D.circleOf_resolveArc_edgeOf c hs u).symm⟩

/-- A dart away from `c` that is joined to `c` by an arc of `D` lies, in every state, on the
circle of the arc chosen for an arc of the smoothed diagram that passes through the smoothing. -/
theorem exists_meetsSmoothing_of_edge_fst_eq {d : D.Dart} (hd : d.1 ≠ c)
    (hd' : (D.edge d).1 = c) :
    ∃ e' : (D.resolve c e).Edge, D.MeetsSmoothing c e e' ∧ ∀ s : D.State, s c = e →
      D.dartCircle s d = D.circleOf s (D.resolveArc c e e') := by
  obtain ⟨u, rfl⟩ := D.exists_resolveDart_eq c e hd
  exact ⟨(D.resolve c e).edgeOf u, Or.inl ⟨u, hd', rfl⟩,
    fun s hs => (D.circleOf_resolveArc_edgeOf c hs u).symm⟩

/-- The dart `2` of `c` lies, in every state with the value `e` at `c`, on the circle of the arc
chosen for an arc of the smoothed diagram. -/
theorem exists_dartCircle_two_eq :
    ∃ e' : (D.resolve c e).Edge, D.MeetsSmoothing c e e' ∧ ∀ s : D.State, s c = e →
      D.dartCircle s (c, 2) = D.circleOf s (D.resolveArc c e e') := by
  obtain ⟨n02, n0a, n0b, nb2, nbb, n2b⟩ := D.smooth_zero_two_ne (fun _ => e) c
  by_cases h1 : (D.edge (c, 2)).1 = c
  swap
  · obtain ⟨e', hm, he'⟩ := exists_meetsSmoothing_of_edge_fst_eq (e := e) h1
      (by rw [D.edge_edge])
    exact ⟨e', hm, fun s hs => (D.dartCircle_edge s (c, 2)).symm.trans (he' s hs)⟩
  by_cases h2 : (D.edge (D.smooth (fun _ => e) (c, 2))).1 = c
  swap
  · obtain ⟨e', hm, he'⟩ := exists_meetsSmoothing_of_edge_fst_eq (e := e) h2
      (by rw [D.edge_edge]; exact D.smooth_fst _ _)
    refine ⟨e', hm, fun s hs => ?_⟩
    rw [← he' s hs, D.dartCircle_edge, D.smooth_eq_of_apply_eq c e hs 2, D.dartCircle_smooth]
  -- both arcs at the second arc of the smoothing end at `c`: a circle is closed up
  have hK : D.edge (c, 2) = D.smooth (fun _ => e) (c, 2) ∨
      ((D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth (fun _ => e) (c, 0))).1 = c ∧
        D.edge (c, 0) ≠ D.smooth (fun _ => e) (c, 0)) := by
    by_cases hK2 : D.edge (c, 2) = D.smooth (fun _ => e) (c, 2)
    · exact Or.inl hK2
    · right
      have hb : D.edge (D.smooth (fun _ => e) (c, 2)) ≠ (c, 2) := fun h =>
        hK2 ((congrArg D.edge h.symm).trans (D.edge_edge _))
      have ha : D.edge (c, 2) = (c, 0) ∨ D.edge (c, 2) = D.smooth (fun _ => e) (c, 0) := by
        rcases D.eq_of_fst_eq c (fun _ => e) h1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (D.edge_ne _)
        · exact absurd h hK2
      have hb' : D.edge (D.smooth (fun _ => e) (c, 2)) = (c, 0) ∨
          D.edge (D.smooth (fun _ => e) (c, 2)) = D.smooth (fun _ => e) (c, 0) := by
        rcases D.eq_of_fst_eq c (fun _ => e) h2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hb
        · exact absurd h (D.edge_ne _)
      have e0 : ∀ {u v : D.Dart}, D.edge u = v → D.edge v = u := fun h => by
        rw [← h, D.edge_edge]
      rcases ha with ha | ha <;> rcases hb' with hb' | hb'
      · exact absurd ((D.edge_edge (c, 2)).symm.trans ((congrArg D.edge (ha.trans hb'.symm)).trans
          (D.edge_edge _))) n2b
      · refine ⟨?_, ?_, ?_⟩
        · rw [e0 ha]
        · rw [e0 hb']
          exact D.smooth_fst _ _
        · rw [e0 ha]
          exact nb2.symm
      · refine ⟨?_, ?_, ?_⟩
        · rw [e0 hb']
          exact D.smooth_fst _ _
        · rw [e0 ha]
        · rw [e0 hb']
          exact nbb.symm
      · exact absurd ((D.edge_edge (c, 2)).symm.trans ((congrArg D.edge (ha.trans hb'.symm)).trans
          (D.edge_edge _))) n2b
  have hloops : (D.resolve c e).loops = D.loops + D.resolveLoops c e := rfl
  by_cases hK0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
  · have hK2 : D.edge (c, 2) = D.smooth (fun _ => e) (c, 2) :=
      hK.resolve_right fun h => h.2.2 hK0
    have hlt : D.loops + 1 < (D.resolve c e).loops := by
      rw [hloops]
      unfold resolveLoops
      rw [if_pos hK0, if_pos hK2]
      omega
    refine ⟨Sum.inr ⟨D.loops + 1, hlt⟩, Or.inr ⟨_, Nat.le_succ _, rfl⟩, fun s _ => ?_⟩
    have h3 : D.resolveArc c e (Sum.inr ⟨D.loops + 1, hlt⟩) = D.edgeOf (c, 2) :=
      (dif_neg (by simp)).trans (if_neg (by simp))
    rw [h3, circleOf_edgeOf]
  · have hlt : D.loops < (D.resolve c e).loops := by
      rw [hloops]
      unfold resolveLoops
      rcases hK with hK2 | hK3
      · rw [if_neg hK0, if_pos hK2]
        omega
      · rw [if_neg hK0, if_pos hK3]
        omega
    refine ⟨Sum.inr ⟨D.loops, hlt⟩, Or.inr ⟨_, le_rfl, rfl⟩, fun s _ => ?_⟩
    have h3 : D.resolveArc c e (Sum.inr ⟨D.loops, hlt⟩) = D.edgeOf (c, 2) :=
      (dif_neg (by simp)).trans (if_neg (fun h => hK0 h.2))
    rw [h3, circleOf_edgeOf]

/-- The dart `0` of `c` lies, in every state with the value `e` at `c`, on the circle of the arc
chosen for an arc of the smoothed diagram. -/
theorem exists_dartCircle_zero_eq :
    ∃ e' : (D.resolve c e).Edge, D.MeetsSmoothing c e e' ∧ ∀ s : D.State, s c = e →
      D.dartCircle s (c, 0) = D.circleOf s (D.resolveArc c e e') := by
  have hloops : (D.resolve c e).loops = D.loops + D.resolveLoops c e := rfl
  by_cases hK0 : D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
  · have hlt : D.loops < (D.resolve c e).loops := by
      rw [hloops]
      unfold resolveLoops
      rw [if_pos hK0]
      omega
    refine ⟨Sum.inr ⟨D.loops, hlt⟩, Or.inr ⟨_, le_rfl, rfl⟩, fun s _ => ?_⟩
    have h3 : D.resolveArc c e (Sum.inr ⟨D.loops, hlt⟩) = D.edgeOf (c, 0) :=
      (dif_neg (by simp)).trans (if_pos ⟨rfl, hK0⟩)
    rw [h3, circleOf_edgeOf]
  · by_cases h1 : (D.edge (c, 0)).1 = c
    · obtain ⟨e', hm, he'⟩ := exists_dartCircle_two_eq (D := D) (c := c) (e := e)
      refine ⟨e', hm, fun s hs => ?_⟩
      rw [← he' s hs, ← D.dartCircle_edge s (c, 0)]
      rcases D.eq_of_fst_eq c (fun _ => e) h1 with h | h | h | h
      · exact absurd h (D.edge_ne _)
      · exact absurd h hK0
      · rw [h]
      · rw [h, D.smooth_eq_of_apply_eq c e hs 2, D.dartCircle_smooth]
    · obtain ⟨e', hm, he'⟩ := exists_meetsSmoothing_of_edge_fst_eq (e := e) h1
        (by rw [D.edge_edge])
      exact ⟨e', hm, fun s hs => (D.dartCircle_edge s (c, 0)).symm.trans (he' s hs)⟩

variable (D c e)

/-- The arc of `D` at the partner of the dart `i` of `c` in the smoothing lies on the same arcs
of the smoothed diagram as the arc at the dart `i`. -/
theorem liesOn_edgeOf_smooth_iff (i : ZMod 4) (e' : (D.resolve c e).Edge) :
    D.LiesOn c e (D.edgeOf (D.smooth (fun _ => e) (c, i))) e' ↔
      D.LiesOn c e (D.edgeOf (c, i)) e' := by
  have key : ∀ s : D.State, s c = e →
      D.circleOf s (D.edgeOf (D.smooth (fun _ => e) (c, i))) = D.circleOf s (D.edgeOf (c, i)) :=
    fun s hs => by
      rw [circleOf_edgeOf, circleOf_edgeOf, D.smooth_eq_of_apply_eq c e hs i, D.dartCircle_smooth]
  exact ⟨fun h s hs => (key s hs).symm.trans (h s hs), fun h s hs => (key s hs).trans (h s hs)⟩

/-- **An arc of a diagram that ends at `c` lies on an arc of the smoothed diagram that passes
through the smoothing.** -/
theorem exists_meetsSmoothing_liesOn {d : D.Dart} (hd : d.1 = c) :
    ∃ e' : (D.resolve c e).Edge, D.MeetsSmoothing c e e' ∧ D.LiesOn c e (D.edgeOf d) e' := by
  rcases D.eq_of_fst_eq c (fun _ => e) hd with h | h | h | h
  · rw [h]
    exact exists_dartCircle_zero_eq
  · obtain ⟨e', hm, he'⟩ := exists_dartCircle_zero_eq (D := D) (c := c) (e := e)
    exact ⟨e', hm, h ▸ (D.liesOn_edgeOf_smooth_iff c e 0 e').2 he'⟩
  · rw [h]
    exact exists_dartCircle_two_eq
  · obtain ⟨e', hm, he'⟩ := exists_dartCircle_two_eq (D := D) (c := c) (e := e)
    exact ⟨e', hm, h ▸ (D.liesOn_edgeOf_smooth_iff c e 2 e').2 he'⟩

/-- **Every arc of a diagram lies on an arc of the diagram smoothed at a crossing.** -/
theorem exists_liesOn_resolve (z : D.Edge) : ∃ e' : (D.resolve c e).Edge, D.LiesOn c e z e' := by
  induction z using D.edge_cases with
  | dart d =>
    by_cases hd : d.1 = c
    · obtain ⟨e', -, he'⟩ := D.exists_meetsSmoothing_liesOn c e hd
      exact ⟨e', he'⟩
    · exact exists_dartCircle_eq_of_fst_ne hd
  | loop i =>
    exact ⟨Sum.inr ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩, D.liesOn_inr c e i _⟩

/-- **An arc of the smoothed diagram that passes through the smoothing carries one of the two
arcs of the smoothing**: the arc of `D` at the dart `0` or at the dart `2` of `c` lies on it. -/
theorem MeetsSmoothing.liesOn {e' : (D.resolve c e).Edge} (h : D.MeetsSmoothing c e e') :
    D.LiesOn c e (D.edgeOf (c, 0)) e' ∨ D.LiesOn c e (D.edgeOf (c, 2)) e' := by
  rcases h with ⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩
  · have h1 : D.LiesOn c e (D.edgeOf (D.edge (D.resolveDart c e u)))
        ((D.resolve c e).edgeOf u) := fun s hs =>
      (D.dartCircle_edge s _).trans (D.liesOn_edgeOf_resolveDart c e u s hs)
    rcases D.eq_of_fst_eq c (fun _ => e) hu with h | h | h | h
    · exact Or.inl (h ▸ h1)
    · exact Or.inl ((D.liesOn_edgeOf_smooth_iff c e 0 _).1 (h ▸ h1))
    · exact Or.inr (h ▸ h1)
    · exact Or.inr ((D.liesOn_edgeOf_smooth_iff c e 2 _).1 (h ▸ h1))
  · have h1 := D.liesOn_resolveArc c e (Sum.inr l)
    have h2 : D.resolveArc c e (Sum.inr l) = D.edgeOf (c, 0) ∨
        D.resolveArc c e (Sum.inr l) = D.edgeOf (c, 2) := by
      by_cases hl0 : l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
      · exact Or.inl ((dif_neg (not_lt.2 hl)).trans (if_pos hl0))
      · exact Or.inr ((dif_neg (not_lt.2 hl)).trans (if_neg hl0))
    rcases h2 with h2 | h2
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inr (h2 ▸ h1)

end Diagram.PD

namespace KhovanovB

open Diagram

variable {D : PD} {c : D.Crossing} {e : Bool}

/-- The lift of an enhanced state of the smoothed diagram gives an arc of `D` the label of the
arc of the smoothed diagram on which it lies. -/
theorem EnhancedState.lift_label_of_liesOn (x : EnhancedState (D.resolve c e)) {z : D.Edge}
    {e' : (D.resolve c e).Edge} (h : D.LiesOn c e z e') :
    x.lift.label (D.circleOf x.lift.state z) = x.label ((D.resolve c e).circleOf x.state e') := by
  rw [h x.lift.state x.lift_state_self]
  exact x.isResolveLift_lift.2 e'

end KhovanovB
