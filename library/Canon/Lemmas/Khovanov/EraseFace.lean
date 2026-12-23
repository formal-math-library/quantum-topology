/-
The cube of circles of a diagram with crossings erased is a face of the cube of the larger diagram.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.IsoInvariance

/-!
# Erasing crossings gives a face of the cube of circles

Let `D` be the diagram `D'` with the crossings of a list `cs` erased, the strands being pulled
straight through them (`Diagram.PD.ErasesVia`), and let the erased crossings be smoothed in a
fixed way `σ`.  Suppose that this smoothing is conjugate, by an involution `π` of the darts at the
erased crossings that commutes with the arcs, to passing straight through these crossings.  Then
the circles of a state of `D` are the circles of the corresponding state of `D'`: the cube of
circles of `D` is a face of the cube of `D'` in the sense of `KhovanovB.CubeFace.IsFace`, without
spectator circle.  This is the situation of a curl and of a bigon whose smoothings do not close
a circle.

## Main results

* `Diagram.PD.dartCircle_eq_iff_linked`: circles of a state as classes of `Diagram.Linked`.
* `Diagram.PD.linked_straightened_iff`: pulling strands straight does not change which darts
  away from the erased crossings are joined.
* `Diagram.PD.ErasesVia.linked_relabelDart_iff`: the circles of a state of the smaller diagram,
  read on the larger diagram.
* `Diagram.PD.linked_smooth_conj_iff`: smoothing against passing straight through, under the
  conjugation `π`.
* `Diagram.PD.ErasesVia.exists_closed_representatives`: a numbering of the strands that close up.
* `Diagram.PD.ErasesVia.exists_component_representatives`: the strands that close up are
  components of the larger diagram.
* `Diagram.PD.ErasesVia.exists_isFace_relabelDart`: the cube of the smaller diagram is a face.
-/

namespace Diagram

namespace PD

/-- The smoothing of a dart depends only on the value of the state at its crossing. -/
theorem smooth_of_state_eq (D : PD) {s s' : D.State} {d : D.Dart} (h : s d.1 = s' d.1) :
    D.smooth s d = D.smooth s' d := by
  unfold smooth
  rw [h]

/-- Two darts give the same circle of a state exactly when they are joined by the arcs and the
smoothing of the state. -/
theorem dartCircle_eq_iff_linked (D : PD) (s : D.State) (d d' : D.Dart) :
    D.dartCircle s d = D.dartCircle s d' ↔ Linked D.edge (D.smooth s) d d' := by
  rw [dartCircle_eq_iff]
  exact circleRel_iff_linked (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (fun d => D.smooth_involutive s d) d d'

/-- A smoothing changed so as to pass straight through some crossings keeps every dart at its
crossing. -/
theorem passThrough_fst (D : PD) (cs : List D.Crossing) (s : D.State) (d : D.Dart) :
    (D.passThrough cs (D.smooth s) d).1 = d.1 := by
  by_cases hd : d.1 ∈ cs
  · rw [D.passThrough_of_mem _ hd]
    rfl
  · rw [D.passThrough_of_notMem _ hd, D.smooth_fst]

/-- Pulling the strands straight through the crossings of a list does not change which darts
away from these crossings are joined, when the second pairing passes straight through them. -/
theorem linked_straightened_iff (D : PD) (cs : List D.Crossing) (t : D.Dart → D.Dart)
    (ht : Function.Involutive t) (htc : ∀ c ∈ cs, ∀ i, t (c, i) = (c, i + 2)) {u v : D.Dart}
    (hu : u.1 ∉ cs) (hv : v.1 ∉ cs) :
    Linked (D.straightened cs) t u v ↔ Linked D.edge t u v := by
  induction cs with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    have hu' : u.1 ∉ cs := fun h => hu (List.mem_cons_of_mem _ h)
    have hv' : v.1 ∉ cs := fun h => hv (List.mem_cons_of_mem _ h)
    have huc : u.1 ≠ c := fun h => hu (h ▸ List.mem_cons_self)
    have hvc : v.1 ≠ c := fun h => hv (h ▸ List.mem_cons_self)
    have ih' := ih (fun c' hc' i => htc c' (List.mem_cons_of_mem _ hc') i) hu' hv'
    have t0 : t (c, 0) = (c, 2) := htc c List.mem_cons_self 0
    have t1 : t (c, 1) = (c, 3) := htc c List.mem_cons_self 1
    have he := D.straightened_involutive cs
    have hne := D.straightened_ne cs
    have hne' : ∀ (w : D.Dart) (i : ZMod 4), w.1 ≠ c → w ≠ (c, i) :=
      fun w i hw h => hw (congrArg Prod.fst h)
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h13 : ((c, 1) : D.Dart) ≠ (c, 3) := mk_ne_mk_of_ne c (by decide)
    have k1 := linked_detach_iff (e := detach (D.straightened cs) (c, 0) (c, 2)) (a := t)
      (detach_involutive he _ _) (fun x => detach_ne hne _ _ x) ht (x := (c, 1))
      (by rw [t1]; exact h13) (u := u) (v := v) (hne' u 1 huc) (by rw [t1]; exact hne' u 3 huc)
      (hne' v 1 hvc) (by rw [t1]; exact hne' v 3 hvc)
    have k0 := linked_detach_iff (e := D.straightened cs) (a := t) he hne ht (x := (c, 0))
      (by rw [t0]; exact h02) (u := u) (v := v) (hne' u 0 huc) (by rw [t0]; exact hne' u 2 huc)
      (hne' v 0 hvc) (by rw [t0]; exact hne' v 2 hvc)
    rw [t1] at k1
    rw [t0] at k0
    exact k1.trans (k0.trans ih')


section Erase

variable {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
  {r : D.Crossing → ZMod 4}

/-- The relabelling of the darts of a diagram with crossings erased carries the arcs to the arcs
pulled straight. -/
theorem ErasesVia.straightened_relabelDart (h : D'.ErasesVia cs D f r) (u : D.Dart) :
    D'.straightened cs (relabelDart f r u) = relabelDart f r (D.edge u) :=
  h.2.2.2.1 u.1 u.2

/-- The relabelling of the darts of a diagram with crossings erased carries the smoothing of a
state to the smoothing of the larger diagram that passes straight through the erased
crossings. -/
theorem ErasesVia.passThrough_relabelDart (h : D'.ErasesVia cs D f r) (s : D'.State)
    (u : D.Dart) :
    D'.passThrough cs (D'.smooth s) (relabelDart f r u) =
      relabelDart f r (D.smooth (fun x => s (f x)) u) := by
  obtain ⟨x, i⟩ := u
  have hx : f x ∉ cs := fun hx => (h.2.2.1 (f x)).1 hx x rfl
  rw [D'.passThrough_of_notMem _ (show (relabelDart f r (x, i)).1 ∉ cs from hx)]
  show D'.smooth s (f x, i + r x) = relabelDart f r (D.smooth (fun x => s (f x)) (x, i))
  unfold smooth
  rw [h.2.2.2.2 x i]
  split
  · exact Prod.ext rfl (add_right_comm i (r x) 1)
  · exact Prod.ext rfl (by show i + r x - 1 = i - 1 + r x; ring)

/-- Two darts of a diagram with crossings erased are joined by its arcs and the smoothing of a
state exactly when their images are joined by the arcs of the larger diagram pulled straight and
the smoothing that passes straight through the erased crossings. -/
theorem ErasesVia.linked_straightened_relabelDart_iff (h : D'.ErasesVia cs D f r)
    (s : D'.State) (x y : D.Dart) :
    Linked (D'.straightened cs) (D'.passThrough cs (D'.smooth s)) (relabelDart f r x)
        (relabelDart f r y) ↔
      Linked D.edge (D.smooth fun x => s (f x)) x y := by
  have hinj := relabelDart_injective h.2.1 r
  have hrange := h.2.2.1
  constructor
  · intro hl
    have key : ∀ {u v : D'.Dart},
        Linked (D'.straightened cs) (D'.passThrough cs (D'.smooth s)) u v →
        (u.1 ∈ cs ↔ v.1 ∈ cs) ∧ ∀ x y, relabelDart f r x = u → relabelDart f r y = v →
          Linked D.edge (D.smooth fun x => s (f x)) x y := by
      intro u v huv
      refine Linked.rec_on (r := fun u v => (u.1 ∈ cs ↔ v.1 ∈ cs) ∧
        ∀ x y, relabelDart f r x = u → relabelDart f r y = v →
          Linked D.edge (D.smooth fun x => s (f x)) x y) ⟨?_, ?_, ?_⟩ ?_ ?_ huv
      · intro u
        refine ⟨Iff.rfl, fun x y hx hy => ?_⟩
        rw [hinj (hx.trans hy.symm)]
        exact Linked.refl _ _ _
      · rintro u v ⟨h1, h2⟩
        exact ⟨h1.symm, fun x y hx hy => (h2 y x hy hx).symm⟩
      · rintro u v w ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨h1.trans h3, fun x z hx hz => ?_⟩
        have hu : u.1 ∉ cs := by
          rw [← hx]
          exact fun hx' => (hrange _).1 hx' x.1 rfl
        have hv : v.1 ∉ cs := fun hv => hu (h1.2 hv)
        obtain ⟨y, hy⟩ := (mem_range_relabelDart_iff (r := r) hrange v).2 hv
        exact (h2 x y hx hy).trans (h4 y z hy hz)
      · intro u
        constructor
        · constructor
          · intro hu
            have h1 := D'.straightened_of_mem (cs := cs) hu u.2
            rw [Prod.mk.eta] at h1
            rw [h1]
            exact hu
          · intro hu
            by_contra hne
            exact D'.straightened_fst_not_mem hne hu
        · intro x y hx hy
          have h1 : y = D.edge x := by
            apply hinj
            rw [hy, ← h.straightened_relabelDart, hx]
          rw [h1]
          exact linked_left _ _ _
      · intro u
        refine ⟨by rw [D'.passThrough_fst], fun x y hx hy => ?_⟩
        have h1 : y = D.smooth (fun x => s (f x)) x := by
          apply hinj
          rw [hy, ← h.passThrough_relabelDart, hx]
        rw [h1]
        exact linked_right _ _ _
    exact (key hl).2 x y rfl rfl
  · exact Linked.map (relabelDart f r) (fun u => (h.straightened_relabelDart u).symm)
      (fun u => (h.passThrough_relabelDart s u).symm)

/-- Two darts of a diagram with crossings erased are joined by its arcs and the smoothing of a
state exactly when their images are joined by the arcs of the larger diagram and the smoothing
that passes straight through the erased crossings. -/
theorem ErasesVia.linked_relabelDart_iff (h : D'.ErasesVia cs D f r) (s : D'.State)
    (x y : D.Dart) :
    Linked D'.edge (D'.passThrough cs (D'.smooth s)) (relabelDart f r x) (relabelDart f r y) ↔
      Linked D.edge (D.smooth fun x => s (f x)) x y := by
  have hx : ∀ x : D.Dart, (relabelDart f r x).1 ∉ cs := fun x hx => (h.2.2.1 _).1 hx x.1 rfl
  rw [← h.linked_straightened_relabelDart_iff s x y]
  exact (D'.linked_straightened_iff cs _ (D'.passThrough_passThrough cs s)
    (fun c hc i => D'.passThrough_of_mem _ hc) (hx x) (hx y)).symm

end Erase

section Conj

variable (D : PD) (cs : List D.Crossing)

/-- **Smoothing and passing through.**  Let `π` be an involution of the darts that moves only
darts at the crossings of the list `cs`, commutes with the arcs, and conjugates the passage
straight through the crossings of `cs` to the smoothing of a state `σ` there.  Then, for every
state `s` that agrees with `σ` on `cs`, two darts are joined by the arcs and the smoothing that
passes straight through `cs` exactly when their images under `π` are joined by the arcs and the
smoothing of `s`. -/
theorem linked_smooth_conj_iff (σ s : D.State) (hσ : ∀ c ∈ cs, s c = σ c)
    (π : Equiv.Perm D.Dart) (hπ : ∀ u, π (π u) = u) (hfix : ∀ u : D.Dart, u.1 ∉ cs → π u = u)
    (hedge : ∀ u, π (D.edge (π u)) = D.edge u)
    (hsm : ∀ u : D.Dart, u.1 ∈ cs → π (D.opp (π u)) = D.smooth σ u) (u v : D.Dart) :
    Linked D.edge (D.smooth s) (π u) (π v) ↔
      Linked D.edge (D.passThrough cs (D.smooth s)) u v := by
  have hmem : ∀ x : D.Dart, (π x).1 ∈ cs ↔ x.1 ∈ cs := by
    intro x
    constructor
    · intro hx
      by_contra hx'
      rw [hfix x hx'] at hx
      exact hx' hx
    · intro hx
      by_contra hx'
      have h1 := hfix (π x) hx'
      rw [hπ] at h1
      rw [← h1] at hx'
      exact hx' hx
  have he : ∀ x, π (D.edge x) = D.edge (π x) := by
    intro x
    have h1 := hedge (π x)
    rwa [hπ] at h1
  have hp : ∀ x, π (D.passThrough cs (D.smooth s) x) = D.smooth s (π x) := by
    intro x
    by_cases hx : x.1 ∈ cs
    · have h1 := hsm (π x) ((hmem x).2 hx)
      rw [hπ] at h1
      rw [D.passThrough_of_mem _ hx, h1]
      exact (D.smooth_of_state_eq (hσ _ ((hmem x).2 hx))).symm
    · rw [D.passThrough_of_notMem _ hx, hfix x hx]
      exact hfix _ (by rw [D.smooth_fst]; exact hx)
  have hp' : ∀ x, π (D.smooth s x) = D.passThrough cs (D.smooth s) (π x) := by
    intro x
    have h1 := hp (π x)
    rw [hπ] at h1
    rw [← h1, hπ]
  constructor
  · intro hl
    have h1 := Linked.map (e' := D.edge) (a' := D.passThrough cs (D.smooth s)) π he hp' hl
    rwa [hπ, hπ] at h1
  · exact Linked.map π he hp

/-- A set of darts joined to each other by the arcs and by a smoothing that passes straight
through the crossings of `cs`, and lying at crossings of `cs` only, does not depend on the
state: the darts joined to one of them for another state are joined to it for the given one. -/
theorem linked_passThrough_of_closed (s s' : D.State) {u : D.Dart}
    (hu : ∀ w, Linked D.edge (D.passThrough cs (D.smooth s)) u w → w.1 ∈ cs) {w : D.Dart}
    (hw : Linked D.edge (D.passThrough cs (D.smooth s')) u w) :
    Linked D.edge (D.passThrough cs (D.smooth s)) u w := by
  have key : Linked D.edge (D.passThrough cs (D.smooth s)) u u ↔
      Linked D.edge (D.passThrough cs (D.smooth s)) u w := by
    refine Linked.rec_on (r := fun x y => Linked D.edge (D.passThrough cs (D.smooth s)) u x ↔
      Linked D.edge (D.passThrough cs (D.smooth s)) u y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hw
    · intro x
      exact ⟨fun h => h.trans (linked_left _ _ x), fun h => h.trans (linked_left _ _ x).symm⟩
    · intro x
      constructor
      · intro h
        have hx : x.1 ∈ cs := hu x h
        rw [D.passThrough_of_mem _ hx, ← D.passThrough_of_mem (D.smooth s) hx]
        exact h.trans (linked_right _ _ x)
      · intro h
        have hx : x.1 ∈ cs := by
          have := hu _ h
          rwa [D.passThrough_fst] at this
        rw [D.passThrough_of_mem _ hx, ← D.passThrough_of_mem (D.smooth s) hx] at h
        exact h.trans (linked_right _ _ x).symm
  exact key.1 (Linked.refl _ _ _)

/-- A set of darts joined to each other by the arcs and by a smoothing that passes straight
through the crossings of `cs`, and lying at crossings of `cs` only, has the same property for
every other state. -/
theorem closed_passThrough_of_closed (s s' : D.State) {u : D.Dart}
    (hu : ∀ w, Linked D.edge (D.passThrough cs (D.smooth s)) u w → w.1 ∈ cs) (w : D.Dart)
    (hw : Linked D.edge (D.passThrough cs (D.smooth s')) u w) : w.1 ∈ cs :=
  hu w (D.linked_passThrough_of_closed cs s s' hu hw)

/-- If every dart of the component through `u` lies at a crossing of `cs`, the darts joined to
`u` by the arcs and by a smoothing that passes straight through the crossings of `cs` are darts
of the component through `u`. -/
theorem linked_opp_of_linked_passThrough (s : D.State) {u : D.Dart}
    (hu : ∀ w, Linked D.edge D.opp u w → w.1 ∈ cs) {w : D.Dart}
    (hw : Linked D.edge (D.passThrough cs (D.smooth s)) u w) : Linked D.edge D.opp u w := by
  have key : Linked D.edge D.opp u u ↔ Linked D.edge D.opp u w := by
    refine Linked.rec_on (r := fun x y => Linked D.edge D.opp u x ↔ Linked D.edge D.opp u y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hw
    · intro x
      exact ⟨fun h => h.trans (linked_left _ _ x), fun h => h.trans (linked_left _ _ x).symm⟩
    · intro x
      constructor
      · intro h
        rw [D.passThrough_of_mem _ (hu x h)]
        exact h.trans (linked_right _ _ x)
      · intro h
        have hx : x.1 ∈ cs := by
          have := hu _ h
          rwa [D.passThrough_fst] at this
        rw [D.passThrough_of_mem _ hx] at h
        exact h.trans (linked_right _ _ x).symm
  exact key.1 (Linked.refl _ _ _)

/-- If every dart joined to `u` by the arcs and by a smoothing that passes straight through the
crossings of `cs` lies at a crossing of `cs`, the darts of the component through `u` are joined
to `u` in this way. -/
theorem linked_passThrough_of_linked_opp (s : D.State) {u : D.Dart}
    (hu : ∀ w, Linked D.edge (D.passThrough cs (D.smooth s)) u w → w.1 ∈ cs) {w : D.Dart}
    (hw : Linked D.edge D.opp u w) : Linked D.edge (D.passThrough cs (D.smooth s)) u w := by
  have key : Linked D.edge (D.passThrough cs (D.smooth s)) u u ↔
      Linked D.edge (D.passThrough cs (D.smooth s)) u w := by
    refine Linked.rec_on (r := fun x y => Linked D.edge (D.passThrough cs (D.smooth s)) u x ↔
        Linked D.edge (D.passThrough cs (D.smooth s)) u y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hw
    · intro x
      exact ⟨fun h => h.trans (linked_left _ _ x), fun h => h.trans (linked_left _ _ x).symm⟩
    · intro x
      constructor
      · intro h
        rw [← D.passThrough_of_mem (D.smooth s) (hu x h)]
        exact h.trans (linked_right _ _ x)
      · intro h
        have hx : x.1 ∈ cs := hu (D.opp x) h
        have hx' := linked_right D.edge (D.passThrough cs (D.smooth s)) x
        rw [D.passThrough_of_mem _ hx] at hx'
        exact h.trans hx'.symm
  exact key.1 (Linked.refl _ _ _)

end Conj


section Representatives

variable {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
  {r : D.Crossing → ZMod 4}

/-- **The closed strands.**  Let `D` be the diagram `D'` with the crossings of a list without
repetitions erased.  The strands of `D'` that close up when they are pulled straight through
the erased crossings can be numbered: there are darts `rep i` of `D'`, one for each of them,
such that for every state the darts joined to `rep i` by the arcs and by passing straight
through the erased crossings all lie at erased crossings, different `rep i` are not joined, and
every dart all of whose companions lie at erased crossings is joined to some `rep i`. -/
theorem ErasesVia.exists_closed_representatives (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) :
    ∃ rep : Fin (D'.closedStrands cs) → D'.Dart, ∀ s : D'.State,
      (∀ i w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) w → w.1 ∈ cs) ∧
      (∀ i i', Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) (rep i') → i = i') ∧
      ∀ u, (∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u w → w.1 ∈ cs) →
        ∃ i, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u (rep i) := by
  classical
  have h1 := h.numCircles_eq hcs (fun _ => false)
  have h2 := D.numCircles_eq (fun _ => false)
  have hloops := h.1
  unfold StateCircles.numCircles at h1 h2
  have hrel : ∀ a b,
      (StateCircles.circleSetoid D.edge (D.smooth fun _ => false)) a b ↔
        (StateCircles.circleSetoid D'.edge (D'.passThrough cs (D'.smooth fun _ => false)))
          (relabelDart f r a) (relabelDart f r b) :=
    fun a b => (h.linked_relabelDart_iff (fun _ => false) a b).symm
  have hcard := Setoid.card_quotient_eq_add_card_not_range _ _ (relabelDart f r) hrel
  set S' := StateCircles.circleSetoid D'.edge (D'.passThrough cs (D'.smooth fun _ => false))
    with hS'
  have hk : Nat.card {q : Quotient S' // ∀ y, q ≠ Quotient.mk S' (relabelDart f r y)} =
      D'.closedStrands cs := by
    omega
  let E := Finite.equivFinOfCardEq hk
  let rep : Fin (D'.closedStrands cs) → D'.Dart := fun i => Quotient.out (E.symm i).1
  have hrep : ∀ i, Quotient.mk S' (rep i) = (E.symm i).1 := fun i => Quotient.out_eq _
  have hnotrange : ∀ u : D'.Dart,
      (∀ y, Quotient.mk S' u ≠ Quotient.mk S' (relabelDart f r y)) ↔
        ∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) u w → w.1 ∈ cs := by
    intro u
    constructor
    · intro hu w hw
      by_contra hw'
      obtain ⟨y, hy⟩ := (mem_range_relabelDart_iff (r := r) h.2.2.1 w).2 hw'
      refine hu y (Quotient.sound ?_)
      rw [hy]
      exact hw
    · intro hu y hy
      have h3 : Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) u
          (relabelDart f r y) := Quotient.exact hy
      exact (h.2.2.1 _).1 (hu _ h3) y.1 rfl
  have R1 : ∀ i w, Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) (rep i) w →
      w.1 ∈ cs := by
    intro i
    refine (hnotrange (rep i)).1 ?_
    rw [hrep]
    exact (E.symm i).2
  have R2 : ∀ i i', Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) (rep i)
      (rep i') → i = i' := by
    intro i i' hl
    have h3 : Quotient.mk S' (rep i) = Quotient.mk S' (rep i') := Quotient.sound hl
    rw [hrep, hrep] at h3
    exact E.symm.injective (Subtype.ext h3)
  have R3 : ∀ u, (∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) u w →
      w.1 ∈ cs) → ∃ i, Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) u
        (rep i) := by
    intro u hu
    refine ⟨E ⟨Quotient.mk S' u, (hnotrange u).2 hu⟩, ?_⟩
    have h3 : Quotient.mk S' (rep (E ⟨Quotient.mk S' u, (hnotrange u).2 hu⟩)) =
        Quotient.mk S' u := by
      rw [hrep, Equiv.symm_apply_apply]
    exact Quotient.exact h3.symm
  refine ⟨rep, fun s => ⟨fun i w hw => ?_, fun i i' hl => ?_, fun u hu => ?_⟩⟩
  · exact D'.closed_passThrough_of_closed cs _ s (R1 i) w hw
  · exact R2 i i' (D'.linked_passThrough_of_closed cs _ s (R1 i) hl)
  · have hu₀ : ∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth fun _ => false)) u w →
        w.1 ∈ cs := fun w hw => D'.closed_passThrough_of_closed cs s _ hu w hw
    obtain ⟨i, hi⟩ := R3 u hu₀
    exact ⟨i, D'.linked_passThrough_of_closed cs s _ hu hi⟩

/-- **The closed strands are components.**  Let `D` be the diagram `D'` with the crossings of a
list without repetitions erased.  There are darts `rep i` of `D'`, one for each strand that
closes up, such that every dart of the component of `D'` through `rep i` lies at an erased
crossing and different `rep i` lie on different components. -/
theorem ErasesVia.exists_component_representatives (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) :
    ∃ rep : Fin (D'.closedStrands cs) → D'.Dart,
      (∀ i w, Linked D'.edge D'.opp (rep i) w → w.1 ∈ cs) ∧
        ∀ i i', Linked D'.edge D'.opp (rep i) (rep i') → i = i' := by
  obtain ⟨rep, hrep⟩ := h.exists_closed_representatives hcs
  obtain ⟨h1, h2, -⟩ := hrep fun _ => false
  exact ⟨rep, fun i w hw => h1 i w (D'.linked_passThrough_of_linked_opp cs _ (h1 i) hw),
    fun i i' hl => h2 i i' (D'.linked_passThrough_of_linked_opp cs _ (h1 i) hl)⟩

/-- **Chosen representatives of the closed strands.**  Let `D` be the diagram `D'` with the
crossings of a list without repetitions erased, and let `rep i` be darts of `D'`, as many as
there are strands that close up, such that every dart of the component of `D'` through `rep i`
lies at an erased crossing and different `rep i` lie on different components.  Then the `rep i`
number the strands that close up, as in `Diagram.PD.ErasesVia.exists_closed_representatives`. -/
theorem ErasesVia.closed_representatives (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup)
    (rep : Fin (D'.closedStrands cs) → D'.Dart)
    (hcl : ∀ i w, Linked D'.edge D'.opp (rep i) w → w.1 ∈ cs)
    (hinj : ∀ i i', Linked D'.edge D'.opp (rep i) (rep i') → i = i') (s : D'.State) :
    (∀ i w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) w → w.1 ∈ cs) ∧
      (∀ i i', Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) (rep i') → i = i') ∧
      ∀ u, (∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u w → w.1 ∈ cs) →
        ∃ i, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u (rep i) := by
  have h1 : ∀ i w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) w → w.1 ∈ cs :=
    fun i w hw => hcl i w (D'.linked_opp_of_linked_passThrough cs s (hcl i) hw)
  have h2 : ∀ i i', Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) (rep i') → i = i' :=
    fun i i' hl => hinj i i' (D'.linked_opp_of_linked_passThrough cs s (hcl i) hl)
  refine ⟨h1, h2, fun u hu => ?_⟩
  obtain ⟨rep₀, hrep₀⟩ := h.exists_closed_representatives hcs
  obtain ⟨-, -, h3⟩ := hrep₀ s
  choose g hg using fun i => h3 (rep i) (h1 i)
  have hginj : Function.Injective g := by
    intro i i' hii
    refine h2 i i' ((hg i).trans ?_)
    rw [hii]
    exact (hg i').symm
  obtain ⟨j, hj⟩ := h3 u hu
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hginj) j
  exact ⟨i, hj.trans (hg i).symm⟩

end Representatives


section Face

variable {D' D : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
  {r : D.Crossing → ZMod 4}

/-- **The cube of a diagram with crossings erased is a face, with chosen closed strands.**  Let
`D` be the diagram `D'` with the crossings of a list `cs` without repetitions erased, let the
states of `D` be extended to states of `D'` by a fixed state `σ` on `cs`, and let `π` be an
involution of the darts of `D'` that moves only darts at the crossings of `cs`, commutes with
the arcs and conjugates the passage straight through the crossings of `cs` to the smoothing of
`σ`.  Let the darts `rep i` number the strands of `D'` that close up, as in
`Diagram.PD.ErasesVia.exists_closed_representatives`.  Then the cube of circles of `D` is a
face, without spectator circle, of the cube of circles of `D'`, by a map of arcs such that: in
every state of the face the image of the arc at a dart of `D` lies on the circle of the
corresponding dart of `D'`; a component of `D` without crossings that is one of `D'` is mapped
to itself; and the others are mapped, in their order, to the arcs at the darts `π (rep i)`. -/
theorem ErasesVia.exists_isFace_of_representatives (h : D'.ErasesVia cs D f r)
    (σ : D'.State) (ext : D.State → D'.State) (hext : ∀ t x, ext t (f x) = t x)
    (hσ : ∀ t c, c ∈ cs → ext t c = σ c)
    (π : Equiv.Perm D'.Dart) (hπ : ∀ u, π (π u) = u) (hfix : ∀ u : D'.Dart, u.1 ∉ cs → π u = u)
    (hedge : ∀ u, π (D'.edge (π u)) = D'.edge u)
    (hsm : ∀ u : D'.Dart, u.1 ∈ cs → π (D'.opp (π u)) = D'.smooth σ u)
    (rep : Fin (D'.closedStrands cs) → D'.Dart)
    (hrep : ∀ s : D'.State,
      (∀ i w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) w → w.1 ∈ cs) ∧
      (∀ i i', Linked D'.edge (D'.passThrough cs (D'.smooth s)) (rep i) (rep i') → i = i') ∧
      ∀ u, (∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u w → w.1 ∈ cs) →
        ∃ i, Linked D'.edge (D'.passThrough cs (D'.smooth s)) u (rep i)) :
    ∃ φ : D.Edge → D'.Edge,
      KhovanovB.CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
      (∀ (t : D.State) (x : D.Dart),
        D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x)) ∧
      (∀ (i : Fin D.loops) (hi : i.val < D'.loops), φ (Sum.inr i) = Sum.inr ⟨i.val, hi⟩) ∧
      ∀ (i : Fin D.loops) (_ : ¬ i.val < D'.loops) (hi' : i.val - D'.loops < D'.closedStrands cs),
        φ (Sum.inr i) = D'.edgeOf (π (rep ⟨i.val - D'.loops, hi'⟩)) := by
  classical
  have hloops := h.1
  have hf := h.2.1
  have hrange := h.2.2.1
  have hj : ∀ x : D.Dart, (relabelDart f r x).1 ∉ cs := fun x hx => (hrange _).1 hx x.1 rfl
  have hπj : ∀ x : D.Dart, π (relabelDart f r x) = relabelDart f r x := fun x => hfix _ (hj x)
  have hstate : ∀ t : D.State, (fun x => ext t (f x)) = t := fun t => funext (hext t)
  -- circles of the large diagram through the images under `π`
  have hA : ∀ (t : D.State) (u v : D'.Dart),
      D'.dartCircle (ext t) (π u) = D'.dartCircle (ext t) (π v) ↔
        Linked D'.edge (D'.passThrough cs (D'.smooth (ext t))) u v := by
    intro t u v
    rw [dartCircle_eq_iff_linked]
    exact D'.linked_smooth_conj_iff cs σ (ext t) (fun c hc => hσ t c hc) π hπ hfix hedge hsm u v
  -- circles through the images of the darts of the small diagram
  have hi : ∀ (t : D.State) (x y : D.Dart),
      D'.dartCircle (ext t) (relabelDart f r x) = D'.dartCircle (ext t) (relabelDart f r y) ↔
        D.dartCircle t x = D.dartCircle t y := by
    intro t x y
    have h1 := hA t (relabelDart f r x) (relabelDart f r y)
    rw [hπj, hπj] at h1
    rw [h1, h.linked_relabelDart_iff (ext t) x y, hstate t, dartCircle_eq_iff_linked]
  -- circles of the closed strands
  have hii : ∀ (t : D.State) (i i' : Fin (D'.closedStrands cs)),
      D'.dartCircle (ext t) (π (rep i)) = D'.dartCircle (ext t) (π (rep i')) ↔ i = i' := by
    intro t i i'
    rw [hA]
    exact ⟨(hrep (ext t)).2.1 i i', fun h => h ▸ Linked.refl _ _ _⟩
  have hiii : ∀ (t : D.State) (i : Fin (D'.closedStrands cs)) (x : D.Dart),
      D'.dartCircle (ext t) (π (rep i)) ≠ D'.dartCircle (ext t) (relabelDart f r x) := by
    intro t i x hc
    rw [← hπj x, hA] at hc
    exact hj x ((hrep (ext t)).1 i _ hc)
  have hiv : ∀ (t : D.State) (d : D'.Dart),
      (∃ x : D.Dart, D'.dartCircle (ext t) d = D'.dartCircle (ext t) (relabelDart f r x)) ∨
        ∃ i, D'.dartCircle (ext t) d = D'.dartCircle (ext t) (π (rep i)) := by
    intro t d
    by_cases hcl : ∀ w, Linked D'.edge (D'.passThrough cs (D'.smooth (ext t))) (π d) w →
        w.1 ∈ cs
    · obtain ⟨i, hi'⟩ := (hrep (ext t)).2.2 (π d) hcl
      refine Or.inr ⟨i, ?_⟩
      have h1 := (hA t (π d) (rep i)).2 hi'
      rwa [hπ] at h1
    · obtain ⟨w, hw'⟩ := not_forall.1 hcl
      obtain ⟨hw, hwcs⟩ := Classical.not_imp.1 hw'
      obtain ⟨x, hx⟩ := (mem_range_relabelDart_iff (r := r) hrange w).2 hwcs
      refine Or.inl ⟨x, ?_⟩
      have h1 := (hA t (π d) (relabelDart f r x)).2 (hx ▸ hw)
      rwa [hπ, hπj] at h1
  -- the map of arcs
  let φ : D.Edge → D'.Edge := Sum.elim
    (fun q => D'.edgeOf (relabelDart f r (Quotient.out q)))
    (fun i => if hi : i.val < D'.loops then Sum.inr ⟨i.val, hi⟩
      else D'.edgeOf (π (rep ⟨i.val - D'.loops, by have := i.2; omega⟩)))
  have hφd : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x) := by
    intro t x
    show D'.dartCircle (ext t) (relabelDart f r (Quotient.out (Quotient.mk D.edgeSetoid x))) = _
    rw [hi]
    have h1 : D.circleOf t (D.edgeOf (Quotient.out (Quotient.mk D.edgeSetoid x))) =
        D.circleOf t (D.edgeOf x) := by
      unfold edgeOf
      rw [Quotient.out_eq]
    exact h1
  have hφl : ∀ (t : D.State) (i : Fin D.loops) (hi : i.val < D'.loops),
      D'.circleOf (ext t) (φ (Sum.inr i)) = Sum.inr ⟨i.val, hi⟩ := by
    intro t i hi
    have h1 : φ (Sum.inr i) = Sum.inr ⟨i.val, hi⟩ := dif_pos hi
    rw [h1]
    rfl
  have hφc : ∀ (t : D.State) (i : Fin D.loops) (hi : ¬ i.val < D'.loops),
      D'.circleOf (ext t) (φ (Sum.inr i)) =
        D'.dartCircle (ext t) (π (rep ⟨i.val - D'.loops, by have := i.2; omega⟩)) := by
    intro t i hi
    have h1 : φ (Sum.inr i) =
        D'.edgeOf (π (rep ⟨i.val - D'.loops, by have := i.2; omega⟩)) := dif_neg hi
    rw [h1]
    rfl
  have hmemcs : ∀ c', (∀ c, f c ≠ c') → c' ∈ cs := fun c' hc' => (hrange c').2 hc'
  refine ⟨φ, ⟨D.circleOf_surjective, fun t => D'.circleOf_surjective (ext t), hf, hext, ?_, ?_,
    ?_, ?_, fun _ _ hw => absurd hw (Set.notMem_empty _), fun _ => Set.notMem_empty _, ?_⟩, hφd,
    fun i hi => dif_pos hi, fun i hi _ => dif_neg hi⟩
  · -- extension of an updated state
    intro t c b
    funext c'
    by_cases hc' : ∃ x, f x = c'
    · obtain ⟨x, rfl⟩ := hc'
      rw [hext]
      by_cases hxc : x = c
      · rw [hxc, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hxc, Function.update_of_ne (fun h' => hxc (hf h')), hext]
    · have hmem : c' ∈ cs := hmemcs c' fun x hx => hc' ⟨x, hx⟩
      rw [hσ _ c' hmem, Function.update_of_ne (fun h' => hc' ⟨c, h'.symm⟩), hσ _ c' hmem]
  · -- the extension away from the image
    intro t t' c' hc'
    rw [hσ t c' (hmemcs c' hc'), hσ t' c' (hmemcs c' hc')]
  · -- arcs on one circle
    intro t x y
    induction x using D.edge_cases with
    | dart d =>
      induction y using D.edge_cases with
      | dart d' =>
        rw [hφd, hφd, hi]
        exact Iff.rfl
      | loop i' =>
        rw [hφd]
        refine ⟨fun h' => ?_, fun h' => absurd h' Sum.inl_ne_inr⟩
        by_cases hi' : i'.val < D'.loops
        · rw [hφl t i' hi'] at h'
          exact absurd h' Sum.inl_ne_inr
        · rw [hφc t i' hi'] at h'
          exact absurd h'.symm (hiii t _ d)
    | loop i =>
      induction y using D.edge_cases with
      | dart d' =>
        rw [hφd]
        refine ⟨fun h' => ?_, fun h' => absurd h' Sum.inr_ne_inl⟩
        by_cases hi' : i.val < D'.loops
        · rw [hφl t i hi'] at h'
          exact absurd h' Sum.inr_ne_inl
        · rw [hφc t i hi'] at h'
          exact absurd h' (hiii t _ d')
      | loop i' =>
        have hR : D.circleOf t (Sum.inr i) = D.circleOf t (Sum.inr i') ↔ i = i' :=
          Sum.inr_injective.eq_iff
        rw [hR]
        by_cases h1 : i.val < D'.loops
        · by_cases h2 : i'.val < D'.loops
          · rw [hφl t i h1, hφl t i' h2]
            constructor
            · intro h'
              have h3 : (⟨i.val, h1⟩ : Fin D'.loops) = ⟨i'.val, h2⟩ := Sum.inr_injective h'
              exact Fin.ext (Fin.mk.inj h3)
            · intro h'
              subst h'
              rfl
          · rw [hφl t i h1, hφc t i' h2]
            refine ⟨fun h' => absurd h' Sum.inr_ne_inl, fun h' => ?_⟩
            rw [h'] at h1
            exact absurd h1 h2
        · by_cases h2 : i'.val < D'.loops
          · rw [hφc t i h1, hφl t i' h2]
            refine ⟨fun h' => absurd h' Sum.inl_ne_inr, fun h' => ?_⟩
            rw [h'] at h1
            exact absurd h2 h1
          · rw [hφc t i h1, hφc t i' h2, hii, Fin.ext_iff, Fin.ext_iff]
            show i.val - D'.loops = i'.val - D'.loops ↔ i.val = i'.val
            omega
  · -- every arc of the large diagram lies on the circle of an image
    intro t x' _
    induction x' using D'.edge_cases with
    | dart d =>
      rcases hiv t d with ⟨x, hx⟩ | ⟨i, hi'⟩
      · exact ⟨D.edgeOf x, by rw [hφd]; exact hx⟩
      · have hlt : D'.loops + i.val < D.loops := by have := i.2; omega
        refine ⟨Sum.inr ⟨D'.loops + i.val, hlt⟩, ?_⟩
        have hnot : ¬ (⟨D'.loops + i.val, hlt⟩ : Fin D.loops).val < D'.loops := by
          show ¬ D'.loops + i.val < D'.loops
          omega
        rw [hφc t _ hnot]
        have hrepi : rep ⟨(⟨D'.loops + i.val, hlt⟩ : Fin D.loops).val - D'.loops,
            by have := i.2; show D'.loops + i.val - D'.loops < _; omega⟩ = rep i :=
          congrArg rep (Fin.ext (Nat.add_sub_cancel_left _ _))
        rw [hrepi]
        exact hi'
    | loop l =>
      have hlt : l.val < D.loops := by have := l.2; omega
      exact ⟨Sum.inr ⟨l.val, hlt⟩, (hφl t ⟨l.val, hlt⟩ l.2).symm⟩
  · -- the marked arcs
    intro t c
    have e0 : relabelDart f r ((c, 0) : D.Dart) = (f c, r c) := Prod.ext rfl (zero_add _)
    have e2 : relabelDart f r ((c, 2) : D.Dart) = (f c, 2 + r c) := rfl
    show (D'.dartCircle (ext t) (f c, 0) = D'.circleOf (ext t) (φ (D.edgeOf (c, 0))) ∧
        D'.dartCircle (ext t) (f c, 2) = D'.circleOf (ext t) (φ (D.edgeOf (c, 2)))) ∨
      (D'.dartCircle (ext t) (f c, 0) = D'.circleOf (ext t) (φ (D.edgeOf (c, 2))) ∧
        D'.dartCircle (ext t) (f c, 2) = D'.circleOf (ext t) (φ (D.edgeOf (c, 0))))
    rw [hφd, hφd, e0, e2]
    exact D'.dartCircle_rot_cases (ext t) (f c) (r c)

/-- **The cube of a diagram with crossings erased is a face, with the images of the arcs.**  Let
`D` be the diagram `D'` with the crossings of a list `cs` without repetitions erased, let the
states of `D` be extended to states of `D'` by a fixed state `σ` on `cs`, and let `π` be an
involution of the darts of `D'` that moves only darts at the crossings of `cs`, commutes with
the arcs and conjugates the passage straight through the crossings of `cs` to the smoothing of
`σ`.  Then the cube of circles of `D` is a face, without spectator circle, of the cube of
circles of `D'`, by a map of arcs such that: in every state of the face the image of the arc at
a dart of `D` lies on the circle of the corresponding dart of `D'`; a component of `D` without
crossings that is one of `D'` is mapped to itself; and each of the others, the strands of `D'`
that close up, is mapped to an arc that ends at an erased crossing. -/
theorem ErasesVia.exists_isFace_relabelDart (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup)
    (σ : D'.State) (ext : D.State → D'.State) (hext : ∀ t x, ext t (f x) = t x)
    (hσ : ∀ t c, c ∈ cs → ext t c = σ c)
    (π : Equiv.Perm D'.Dart) (hπ : ∀ u, π (π u) = u) (hfix : ∀ u : D'.Dart, u.1 ∉ cs → π u = u)
    (hedge : ∀ u, π (D'.edge (π u)) = D'.edge u)
    (hsm : ∀ u : D'.Dart, u.1 ∈ cs → π (D'.opp (π u)) = D'.smooth σ u) :
    ∃ φ : D.Edge → D'.Edge,
      KhovanovB.CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
      (∀ (t : D.State) (x : D.Dart),
        D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x)) ∧
      (∀ (i : Fin D.loops) (hi : i.val < D'.loops), φ (Sum.inr i) = Sum.inr ⟨i.val, hi⟩) ∧
      ∀ i : Fin D.loops, ¬ i.val < D'.loops →
        ∃ u : D'.Dart, u.1 ∈ cs ∧ φ (Sum.inr i) = D'.edgeOf u := by
  obtain ⟨rep, hrep⟩ := h.exists_closed_representatives hcs
  obtain ⟨φ, hF, hφd, hφl, hφc⟩ := h.exists_isFace_of_representatives σ ext hext hσ π hπ hfix hedge
    hsm rep hrep
  have hloops := h.1
  refine ⟨φ, hF, hφd, hφl, fun i hi =>
    ⟨π (rep ⟨i.val - D'.loops, by have := i.2; omega⟩), ?_, hφc i hi _⟩⟩
  -- the representative of a closed strand lies at an erased crossing
  by_contra hu
  have h1 := hfix _ hu
  rw [hπ] at h1
  rw [← h1] at hu
  exact hu ((hrep fun _ => false).1 _ _ (Linked.refl _ _ _))

end Face

end PD

end Diagram
