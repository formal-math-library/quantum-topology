import Canon.Lemmas.Diagram.CircleFlux
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Published2.SeifertCircle

/-!
# The two sides of a Seifert circle

A Seifert circle of an oriented link diagram carries an integer flow, and by Euler's formula this
flow has a potential on the corners of the diagram.  The potential jumps by one across the circle
and nowhere else, so that the two sides of the circle are different, and every other Seifert circle
lies on one of them.

## Main results

* `Published2.SeifertCircle.out_smooth`: the smoothing of a crossing respects the directions.
* `Published2.SeifertCircle.exists_potential`: the potential of a Seifert circle.
* `Published2.SeifertCircle.out_eq_of_walk`: any two walks from one Seifert circle to another begin
  on the same side of the first and end on the same side of the second.
* `Published2.SeifertCircle.isIncoherent_iff_of_walk`: one walk tells whether two circles are
  incoherent.
* `Published2.SeifertCircle.exists_walk`: in a diagram in one piece there is such a walk.
-/

namespace Published2.SeifertCircle

open Diagram

variable {D : PD} {o : D.Orientation}

/-- The smoothing joins a dart at which a strand arrives to one at which a strand leaves. -/
theorem out_smooth (d : D.Dart) : o.out (D.smooth (D.seifertResolution o) d) = !o.out d := by
  have key : ∀ (f : ZMod 4 → Bool) (b : Bool), (∀ j, f (j + 2) = !f j) → ∀ i,
      f (if (decide (i = 1 ∨ i = 3) == b) =
          decide ((if (f 0 == f 1) != b then (1 : ℤ) else -1) = -1) then i + 1 else i - 1) =
        !f i := by
    decide
  rw [← key (fun j => o.out (d.1, j)) (D.oddOver d.1) (fun j => o.out_opp (d.1, j)) d.2, PD.smooth,
    D.isOver_eq]
  exact (apply_ite o.out _ _ _).trans (apply_ite (fun j => o.out (d.1, j)) _ _ _).symm

/-- The two darts of an edge lie on one Seifert circle. -/
theorem through_edge (d : D.Dart) : through D o (D.edge d) = through D o d :=
  D.dartCircle_edge _ d

/-- The two darts joined by the smoothing of a crossing lie on one Seifert circle. -/
theorem through_smooth (d : D.Dart) :
    through D o (D.smooth (D.seifertResolution o) d) = through D o d :=
  D.dartCircle_smooth _ d

private theorem smooth_eq (s : D.State) (d : D.Dart) :
    D.smooth s d = D.rot d ∨ D.rot (D.smooth s d) = d := by
  unfold PD.smooth
  split
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (sub_add_cancel d.2 1))

/-- Two neighbouring darts of a crossing, at one of which a strand arrives while a strand leaves at
the other, lie on one Seifert circle. -/
theorem through_rot {d : D.Dart} (h : o.out (D.rot d) = !o.out d) :
    through D o (D.rot d) = through D o d := by
  rcases smooth_eq (D.seifertResolution o) d with h1 | h1
  · rw [← h1, through_smooth]
  · have h2 := o.out_opp (D.smooth (D.seifertResolution o) d)
    have h3 : ∀ e : D.Dart, D.opp e = D.rot (D.rot e) := fun e =>
      Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 = i + 1 + 1) e.2)
    rw [out_smooth, h3, h1, h] at h2
    simp at h2

private theorem smooth_fst (s : D.State) (d : D.Dart) : (D.smooth s d).1 = d.1 := by
  unfold PD.smooth
  split <;> rfl

/-- The flow once around the Seifert circle `C`: it is `1` at the darts where `C` leaves a crossing,
`-1` where it arrives, and `0` off `C`. -/
def flow (C : D.Circle (D.seifertResolution o)) (d : D.Dart) : ℤ :=
  if through D o d = C then (if o.out d = true then 1 else -1) else 0

/-- The flow changes sign along an edge. -/
theorem flow_edge (C : D.Circle (D.seifertResolution o)) (d : D.Dart) :
    flow C (D.edge d) = -flow C d := by
  unfold flow
  rw [through_edge, o.out_edge]
  cases o.out d <;> split <;> simp

/-- The flow changes sign along a smoothing arc. -/
theorem flow_smooth (C : D.Circle (D.seifertResolution o)) (d : D.Dart) :
    flow C (D.smooth (D.seifertResolution o) d) = -flow C d := by
  unfold flow
  rw [through_smooth, out_smooth]
  cases o.out d <;> split <;> simp

/-- A Seifert circle has a potential: a function on the corners that is constant along every region
and jumps across an edge by the flow of the circle. -/
theorem exists_potential (C : D.Circle (D.seifertResolution o)) :
    ∃ g : D.Dart → ℚ, (∀ x, g (D.nextCorner x) = g x) ∧ ∀ x, g x - g (D.edge x) = flow C x := by
  have h0 : ∀ c i, (c, (D.smooth (D.seifertResolution o) (c, i)).2) =
      D.smooth (D.seifertResolution o) (c, i) := fun c i => Prod.ext (smooth_fst _ (c, i)).symm rfl
  obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential (flow C) (flow_edge C) fun c => by
    refine Finset.sum_involution (fun i _ => (D.smooth (D.seifertResolution o) (c, i)).2)
      ?_ ?_ ?_ ?_
    · intro i _
      rw [h0, flow_smooth, add_neg_cancel]
    · intro i _ _ h
      have h3 := out_smooth (o := o) (c, i)
      rw [show D.smooth (D.seifertResolution o) (c, i) = (c, i) from
        Prod.ext (smooth_fst _ (c, i)) h] at h3
      simp at h3
    · exact fun _ _ => Finset.mem_univ _
    · intro i _
      rw [h0, D.smooth_involutive]
  exact ⟨g, h1, fun x => (h2 x).symm⟩

/-- The potential is constant along every Seifert circle, but for the jump across `C`. -/
theorem potential_through {C : D.Circle (D.seifertResolution o)} {g : D.Dart → ℚ}
    (h1 : ∀ x, g (D.nextCorner x) = g x) (h2 : ∀ x, g x - g (D.edge x) = flow C x) {x y : D.Dart}
    (h : through D o x = through D o y) :
    g x + (if through D o x = C ∧ o.out x = false then 1 else 0) =
      g y + (if through D o y = C ∧ o.out y = false then 1 else 0) := by
  have hrot : ∀ x, g x - g (D.rot x) = flow C x := fun x => by
    rw [← h2, ← h1 (D.edge x)]
    congr 2
    exact congrArg D.rot (D.edge_edge x).symm
  have key : ∀ x y : D.Dart, through D o y = through D o x → o.out y = !o.out x →
      g x - g y = flow C x →
      g x + (if through D o x = C ∧ o.out x = false then 1 else 0) =
        g y + (if through D o y = C ∧ o.out y = false then 1 else 0) := by
    intro x y hxy ho hg
    rw [hxy, ho]
    unfold flow at hg
    cases hx : o.out x <;> by_cases hC : through D o x = C <;> simp [hx, hC] at hg ⊢ <;> linarith
  induction (D.dartCircle_eq_iff_circleSetoid _ _ _).1 h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact key _ _ (through_edge x) (o.out_edge x) (h2 x)
    · refine key _ _ (through_smooth x) (out_smooth x) ?_
      rcases smooth_eq (D.seifertResolution o) x with h | h
      · rw [h]
        exact hrot x
      · have h3 := hrot (D.smooth (D.seifertResolution o) x)
        rw [h, flow_smooth] at h3
        push_cast at h3
        linarith
  | refl x => rfl
  | symm x y hxy ih => exact (ih ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 hxy)).symm
  | trans x y z hxy hyz ih1 ih2 =>
    exact (ih1 ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 hxy)).trans
      (ih2 ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 hyz))

/-- One step of a walk on the sphere that crosses neither of the Seifert circles `C` and `C'`:
around a region to its next corner, or across an edge of another circle. -/
def Step (C C' : D.Circle (D.seifertResolution o)) (x y : D.Dart) : Prop :=
  y = D.nextCorner x ∨ (y = D.edge x ∧ through D o x ≠ C ∧ through D o x ≠ C')

/-- The potential of `C` does not change on a walk that does not cross `C`. -/
theorem potential_walk {C C' : D.Circle (D.seifertResolution o)} {g : D.Dart → ℚ}
    (h1 : ∀ x, g (D.nextCorner x) = g x) (h2 : ∀ x, g x - g (D.edge x) = flow C x) {a b : D.Dart}
    (h : Relation.EqvGen (Step C C') a b) : g a = g b := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨rfl, hx, -⟩
    · exact (h1 x).symm
    · have h3 := h2 x
      rw [flow, if_neg hx] at h3
      push_cast at h3
      linarith
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- A walk can be taken backwards. -/
theorem walk_symm {C C' : D.Circle (D.seifertResolution o)} {a b : D.Dart}
    (h : Relation.EqvGen (Step C C') a b) : Relation.EqvGen (Step C' C) b a :=
  .symm _ _ (h.mono fun _ _ h => h.imp_right (And.imp_right And.symm))

private theorem out_eq_of_walk_left {C C' : D.Circle (D.seifertResolution o)} (hC : C ≠ C')
    {a b a' b' : D.Dart} (ha : through D o a = C) (hb : through D o b = C')
    (ha' : through D o a' = C) (hb' : through D o b' = C')
    (h : Relation.EqvGen (Step C C') a b) (h' : Relation.EqvGen (Step C C') a' b') :
    o.out a = o.out a' := by
  obtain ⟨g, h1, h2⟩ := exists_potential C
  have h3 := potential_through h1 h2 (ha.trans ha'.symm)
  have h4 := potential_through h1 h2 (hb.trans hb'.symm)
  rw [potential_walk h1 h2 h, potential_walk h1 h2 h'] at h3
  rw [hb, hb', if_neg fun h => hC h.1.symm, if_neg fun h => hC h.1.symm] at h4
  rw [ha, ha'] at h3
  cases hx : o.out a <;> cases hx' : o.out a' <;> simp [hx, hx'] at h3 ⊢ <;> linarith

/-- The walks between two Seifert circles that cross neither of them all begin on one side of the
first circle and end on one side of the second. -/
theorem out_eq_of_walk {C C' : D.Circle (D.seifertResolution o)} (hC : C ≠ C')
    {a b a' b' : D.Dart} (ha : through D o a = C) (hb : through D o b = C')
    (ha' : through D o a' = C) (hb' : through D o b' = C')
    (h : Relation.EqvGen (Step C C') a b) (h' : Relation.EqvGen (Step C C') a' b') :
    o.out a = o.out a' ∧ o.out b = o.out b' :=
  ⟨out_eq_of_walk_left hC ha hb ha' hb' h h',
    out_eq_of_walk_left hC.symm hb ha hb' ha' (walk_symm h) (walk_symm h')⟩

/-- One walk between two Seifert circles tells whether they are incoherent. -/
theorem isIncoherent_iff_of_walk {C C' : D.Circle (D.seifertResolution o)} (hC : C ≠ C')
    {a b : D.Dart} (ha : through D o a = C) (hb : through D o b = C')
    (h : Relation.EqvGen (Step C C') a b) : IsIncoherent D o C C' ↔ o.out a = o.out b := by
  refine ⟨fun ⟨_, a', b', ha', hb', he, h'⟩ => ?_, fun he => ⟨hC, a, b, ha, hb, he, h⟩⟩
  obtain ⟨h1, h2⟩ := out_eq_of_walk hC ha hb ha' hb' h h'
  rw [h1, he, h2]

/-- In a diagram in one piece any two Seifert circles are joined by a walk that crosses neither of
them. -/
theorem exists_walk (hD : D.numPieces = 1) (x y : D.Dart) :
    ∃ a b, through D o a = through D o x ∧ through D o b = through D o y ∧
      Relation.EqvGen (Step (o := o) (through D o x) (through D o y)) a b := by
  by_contra! hn
  set R := Relation.EqvGen (Step (o := o) (through D o x) (through D o y))
  -- every corner is reached from the circle of `x`
  let P : D.Dart → Prop := fun z => ∃ a, through D o a = through D o x ∧ R a z
  have hnext : ∀ z, P z → P (D.nextCorner z) := fun z ⟨a, ha, h⟩ =>
    ⟨a, ha, h.trans _ _ _ (.rel _ _ (Or.inl rfl))⟩
  have hedge : ∀ z, P z → P (D.edge z) := fun z ⟨a, ha, h⟩ => by
    by_cases hx : through D o z = through D o x
    · exact ⟨D.edge z, (through_edge z).trans hx, .refl _⟩
    · exact ⟨a, ha, h.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hx, fun hy => hn a z ha hy h⟩))⟩
  have hrot : ∀ z, P z → P (D.rot z) := fun z hz => by
    have := hnext _ (hedge z hz)
    rwa [show D.nextCorner (D.edge z) = D.rot z from congrArg D.rot (D.edge_edge z)] at this
  have hall : ∀ c i, P (c, i) → ∀ j, P (c, j) := by
    intro c i hi j
    have h1 := hrot _ hi
    have h2 := hrot _ h1
    have h3 := hrot _ h2
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1) i j
    exacts [hi, h1, h2, h3]
  obtain ⟨a, ha, h⟩ := PD.forall_crossing_of_closed hD (p := fun c => ∀ j, P (c, j))
    (fun d hd => hall _ _ (hedge d (hd d.2))) (hall x.1 x.2 ⟨x, rfl, .refl _⟩) y.1 y.2
  exact hn a y ha rfl h

end Published2.SeifertCircle
