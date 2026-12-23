/-
The arcs of a planar oriented diagram with a crossing smoothed, for the skein-template walk.
-/
import Canon.Lemmas.Homfly.TemplateRegular
import Canon.Lemmas.Homfly.TemplateSplice
import Canon.Lemmas.LinkPoly.MarkingSmooth
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.SkeinWrithe

/-!
# The arcs of a smoothed diagram

The skein-template walk that splices a crossing `x` of an oriented diagram from the start runs
through the system of arcs `(netOf D o).contract x`, in which every arc stands for the chain of
arcs through `x` that it ends.  This file shows that, for a planar code, this system is the system
of arcs of the diagram with `x` replaced by the smoothing that respects the orientation.

## Main statements

* `LinkPoly.Template.edge_ne_opp_of_isPlanar`: in a planar code no strand comes back at once to
  the crossing that it leaves, on the same strand.
* `LinkPoly.Template.edge_spliceArc`: an arc of the smoothed diagram ends where the last arc of
  its chain ends; `hit_spliceArc`, `str_spliceArc`, `turn_spliceArc`, `isOver_spliceArc`,
  `sign_skip` and `spliceArc_injective` make `spliceArc` an embedding of systems of arcs.
* `LinkPoly.Template.resolveLoops_eq_loopCount`: the circles closed up by the smoothing are the
  circles through `x` alone.
* `LinkPoly.Template.exists_map_spliceArc_eq`: a numbering of the arcs of the diagram induces
  one of the arcs of the smoothed diagram.
-/

namespace LinkPoly

namespace Template

open Diagram PD Descent

section Darts

variable {D : PD}

/-- On a planar code no arc joins a dart to the opposite dart of its crossing: a strand that
leaves a crossing does not come back to it along the same strand at once. -/
theorem edge_ne_opp_of_isPlanar (h : D.IsPlanar) (d : D.Dart) : D.edge d ≠ D.opp d := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  intro he
  have h3 := h2 d
  rw [he, D.checkerboard_opp h1 h2] at h3
  cases hχ : χ d <;> simp [hχ] at h3

/-- The dart at which a strand leaves a spliced crossing is not the opposite dart. -/
theorem turnDart_ne_opp (o : D.Orientation) (e : D.Dart) : turnDart o e ≠ D.opp e := by
  have key : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 := by decide
  intro h
  have h' := congrArg Prod.snd h
  unfold turnDart at h'
  split_ifs at h'
  · exact (key e.2).1 h'
  · exact (key e.2).2 h'

/-- At a dart at which a strand arrives, the splice of the crossing is the smoothing that
respects the orientation. -/
theorem turnDart_eq_smooth (o : D.Orientation) {e : D.Dart} (he : o.out e = false) :
    turnDart o e = D.smooth (fun _ => D.orientedState o e.1) e := by
  obtain ⟨c, i⟩ := e
  have h1 := D.out_smooth_orientedState (c := c) o i
  rw [he] at h1
  have e3 : D.opp (c, i + 1) = (c, i - 1) := by
    have : ∀ i : ZMod 4, i + 1 + 2 = i - 1 := by decide
    exact Prod.ext rfl (this i)
  by_cases hs : D.isOver (c, i) = D.orientedState o c
  · have e1 : D.smooth (fun _ => D.orientedState o c) (c, i) = (c, i + 1) := if_pos hs
    rw [e1] at h1 ⊢
    exact if_pos h1
  · have e1 : D.smooth (fun _ => D.orientedState o c) (c, i) = (c, i - 1) := if_neg hs
    rw [e1] at h1 ⊢
    have h2 := o.out_opp (c, i + 1)
    rw [e3, h1] at h2
    have h3 : ¬ o.out (c, i + 1) = true := by
      intro h
      rw [h] at h2
      exact absurd h2 (by decide)
    exact if_neg h3

end Darts

section Smoothing

variable {D : PD} (o : D.Orientation)

/-- In a planar code, a strand that leaves a crossing along its splice, after arriving there
along the arc `d`, does not arrive at this crossing again at the end of its next arc, unless that
arc is `d` itself. -/
theorem edge_turnDart_fst_ne (hD : D.IsPlanar) {d : D.Dart} (hd : o.out d = true)
    (hne : turnDart o (D.edge d) ≠ d) :
    (D.edge (turnDart o (D.edge d))).1 ≠ (D.edge d).1 := by
  intro hx
  have hp : o.out (D.edge d) = false := by rw [o.out_edge, hd]; rfl
  have hu : o.out (turnDart o (D.edge d)) = true := out_turnDart o _
  have hq : o.out (D.opp (turnDart o (D.edge d))) = false := by rw [o.out_opp, hu]; rfl
  have hw : o.out (D.edge (turnDart o (D.edge d))) = false := by rw [o.out_edge, hu]; rfl
  have hpq : D.edge d ≠ D.opp (turnDart o (D.edge d)) := by
    intro h
    have h' := congrArg D.opp h
    rw [D.opp_opp] at h'
    exact turnDart_ne_opp o (D.edge d) h'.symm
  rcases eq_or_eq_of_out_eq o (z := D.edge d) (z' := D.opp (turnDart o (D.edge d)))
    (w := D.edge (turnDart o (D.edge d))) (turnDart_fst o _) hx hpq (hq.trans hp.symm)
    (hw.trans hp.symm) with h | h
  · exact hne (by rw [← D.edge_edge (turnDart o (D.edge d)), h, D.edge_edge])
  · exact edge_ne_opp_of_isPlanar hD _ h

/-- In a planar code, the chain of arcs through a spliced crossing that begins with an arc ending
there has one more arc: the arc that continues it along the splice. -/
theorem last_netOf_of_hit_eq (hD : D.IsPlanar) (x : D.Crossing) (a : Arc D o)
    (h : (netOf D o).hit a = x) : (netOf D o).last x a = (netOf D o).turn a := by
  unfold Net.last
  rw [if_pos h]
  by_cases hc : (netOf D o).turn a = a
  · rw [hc, if_pos h, hc]
  · rw [if_neg]
    intro h'
    refine edge_turnDart_fst_ne o hD a.2 (fun e => hc (Subtype.ext e)) ?_
    exact h'.trans h.symm

variable (x : D.Crossing) {o' : (D.resolve x (D.orientedState o x)).Orientation}
  (hI : o.IsInduced x (D.orientedState o x) o')

/-- The arc of the diagram at the dart from which an arc of the smoothed diagram comes. -/
def resolveArc (a : Arc (D.resolve x (D.orientedState o x)) o') : Arc D o :=
  ⟨D.resolveDart x (D.orientedState o x) a.1, (hI.1 a.1).symm.trans a.2⟩

/-- The arc of the diagram that ends where an arc of the smoothed diagram ends: the last arc of
the chain through the smoothed crossing that begins where the arc of the smoothed diagram
begins. -/
def spliceArc (a : Arc (D.resolve x (D.orientedState o x)) o') : Arc D o :=
  (netOf D o).last x (resolveArc o x hI a)

/-- **The end of an arc of the smoothed diagram.**  In a planar code, an arc of the smoothed
diagram ends at the dart at which the last arc of its chain ends. -/
theorem edge_spliceArc (hD : D.IsPlanar) (a : Arc (D.resolve x (D.orientedState o x)) o') :
    D.edge (spliceArc o x hI a).1 =
      D.resolveDart x (D.orientedState o x) ((D.resolve x (D.orientedState o x)).edge a.1) := by
  have hne : (resolveArc o x hI a).1.1 ≠ x := D.resolveDart_fst_ne x _ a.1
  rw [D.resolveDart_edge]
  unfold spliceArc
  by_cases h : (netOf D o).hit (resolveArc o x hI a) = x
  · rw [last_netOf_of_hit_eq o hD x _ h]
    have hp : o.out (D.edge (resolveArc o x hI a).1) = false := by
      rw [o.out_edge, (resolveArc o x hI a).2]; rfl
    have hu : turnDart o (D.edge (resolveArc o x hI a).1) ≠ (resolveArc o x hI a).1 := by
      intro e
      apply hne
      rw [← e, turnDart_fst]
      exact h
    have h2 := edge_turnDart_fst_ne o hD (resolveArc o x hI a).2 hu
    have h3 : (D.edge (resolveArc o x hI a).1).1 = x := h
    rw [h3] at h2
    have hs := turnDart_eq_smooth o hp
    rw [h3] at hs
    have hR : D.resolveEdge x (D.orientedState o x) (D.resolveDart x (D.orientedState o x) a.1) =
        D.edge (D.smooth (fun _ => D.orientedState o x) (D.edge (resolveArc o x hI a).1)) :=
      D.resolveEdge_of_edge x _ _ hne h (hs ▸ h2)
    rw [hR, ← hs]
    rfl
  · rw [Net.last_of_hit_ne h]
    exact (D.resolveEdge_of_ne x _ (resolveArc o x hI a).1 hne h).symm

/-- Different arcs of the smoothed diagram end where different arcs of the diagram end. -/
theorem spliceArc_injective (hD : D.IsPlanar) : Function.Injective (spliceArc o x hI) := by
  intro a a' h
  have h1 := edge_spliceArc o x hI hD a
  rw [h, edge_spliceArc o x hI hD a'] at h1
  have h2 := D.resolveDart_injective x _ h1
  exact Subtype.ext (by
    rw [← (D.resolve x (D.orientedState o x)).edge_edge a.1, ← h2,
      (D.resolve x (D.orientedState o x)).edge_edge])

/-- An arc of the smoothed diagram ends at the crossing at which the last arc of its chain
ends. -/
theorem hit_spliceArc (hD : D.IsPlanar) (a : Arc (D.resolve x (D.orientedState o x)) o') :
    ((netOf D o).contract x).hit (spliceArc o x hI a) =
      skip x ((netOf (D.resolve x (D.orientedState o x)) o').hit a) :=
  congrArg Prod.fst (edge_spliceArc o x hI hD a)

/-- An arc of the smoothed diagram arrives on the over strand exactly when the last arc of its
chain does. -/
theorem isOver_spliceArc (hD : D.IsPlanar) (a : Arc (D.resolve x (D.orientedState o x)) o') :
    ((netOf D o).contract x).isOver (spliceArc o x hI a) =
      (netOf (D.resolve x (D.orientedState o x)) o').isOver a :=
  congrArg D.isOver (edge_spliceArc o x hI hD a)

/-- The arc that continues an arc of the smoothed diagram straight is the arc whose chain begins
with the arc that continues the last arc of its chain straight. -/
theorem str_spliceArc (hD : D.IsPlanar) (a : Arc (D.resolve x (D.orientedState o x)) o') :
    ((netOf D o).contract x).str (spliceArc o x hI a) =
      spliceArc o x hI ((netOf (D.resolve x (D.orientedState o x)) o').str a) := by
  have h : (netOf D o).str (spliceArc o x hI a) =
      resolveArc o x hI ((netOf (D.resolve x (D.orientedState o x)) o').str a) :=
    Subtype.ext (congrArg D.opp (edge_spliceArc o x hI hD a))
  exact congrArg ((netOf D o).last x) h

/-- The arc that continues an arc of the smoothed diagram along a splice is the arc whose chain
begins with the arc that continues the last arc of its chain along that splice. -/
theorem turn_spliceArc (hD : D.IsPlanar) (a : Arc (D.resolve x (D.orientedState o x)) o') :
    ((netOf D o).contract x).turn (spliceArc o x hI a) =
      spliceArc o x hI ((netOf (D.resolve x (D.orientedState o x)) o').turn a) := by
  have key : ∀ y : (D.resolve x (D.orientedState o x)).Dart,
      turnDart o (D.resolveDart x (D.orientedState o x) y) =
        D.resolveDart x (D.orientedState o x) (turnDart o' y) := by
    intro y
    have e : o'.out (y.1, y.2 + 1) = o.out (skip x y.1, y.2 + 1) := hI.1 (y.1, y.2 + 1)
    unfold turnDart
    rw [e]
    change (if o.out (skip x y.1, y.2 + 1) = true then _ else _) = _
    by_cases hc : o.out (skip x y.1, y.2 + 1) = true
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc]
      rfl
  have h : (netOf D o).turn (spliceArc o x hI a) =
      resolveArc o x hI ((netOf (D.resolve x (D.orientedState o x)) o').turn a) := by
    refine Subtype.ext ?_
    change turnDart o (D.edge (spliceArc o x hI a).1) = _
    rw [edge_spliceArc o x hI hD a, key]
    rfl
  exact congrArg ((netOf D o).last x) h

include hI in
/-- The crossings of the smoothed diagram keep their signs. -/
theorem sign_skip (k : (D.resolve x (D.orientedState o x)).Crossing) :
    ((netOf D o).contract x).sign (skip x k) =
      (netOf (D.resolve x (D.orientedState o x)) o').sign k :=
  (D.sign_resolve o x _ o' hI k).symm

/-- The number of elements of a finite type that are one of two given elements, each subject to
a condition. -/
theorem card_filter_eq_or_eq {α : Type*} [Fintype α] [DecidableEq α] {u v : α} (huv : u ≠ v)
    (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] :
    (Finset.univ.filter fun a : α => (a = u ∧ c₁) ∨ (a = v ∧ c₂)).card =
      (if c₁ then 1 else 0) + (if c₂ then 1 else 0) := by
  by_cases h1 : c₁ <;> by_cases h2 : c₂
  · have e : (Finset.univ.filter fun a : α => (a = u ∧ c₁) ∨ (a = v ∧ c₂)) =
        {u, v} := by
      ext a
      simp [h1, h2]
    rw [e, Finset.card_pair huv, if_pos h1, if_pos h2]
  · have e : (Finset.univ.filter fun a : α => (a = u ∧ c₁) ∨ (a = v ∧ c₂)) = {u} := by
      ext a
      simp [h1, h2]
    rw [e, Finset.card_singleton, if_pos h1, if_neg h2]
  · have e : (Finset.univ.filter fun a : α => (a = u ∧ c₁) ∨ (a = v ∧ c₂)) = {v} := by
      ext a
      simp [h1, h2]
    rw [e, Finset.card_singleton, if_neg h1, if_pos h2]
  · have e : (Finset.univ.filter fun a : α => (a = u ∧ c₁) ∨ (a = v ∧ c₂)) = ∅ := by
      ext a
      simp [h1, h2]
    rw [e, Finset.card_empty, if_neg h1, if_neg h2]

/-- **The circles closed up by the smoothing.**  In a planar code, the circles without crossings
that appear when a crossing is replaced by the smoothing that respects the orientation are the
circles through this crossing alone that the walk counts. -/
theorem resolveLoops_eq_loopCount (hD : D.IsPlanar) (x : D.Crossing) :
    D.resolveLoops x (D.orientedState o x) = (netOf D o).loopCount x := by
  have hex : ∃ p : D.Dart, p.1 = x ∧ o.out p = false := by
    cases h : o.out (x, 0)
    · exact ⟨(x, 0), rfl, h⟩
    · refine ⟨D.opp (x, 0), rfl, ?_⟩
      rw [o.out_opp, h]
      rfl
  obtain ⟨p, rfl, hpo⟩ := hex
  have hu : o.out (turnDart o p) = true := out_turnDart o p
  have hqo : o.out (D.opp (turnDart o p)) = false := by rw [o.out_opp, hu]; rfl
  have hq1 : (D.opp (turnDart o p)).1 = p.1 := turnDart_fst o p
  have hpq : p ≠ D.opp (turnDart o p) := by
    intro h
    have h' := congrArg D.opp h
    rw [D.opp_opp] at h'
    exact turnDart_ne_opp o p h'.symm
  have hNp : nextPass D p ≠ p := by
    intro h
    rw [nextPass_apply] at h
    exact edge_ne_opp_of_isPlanar hD (D.opp p) (by rw [h, D.opp_opp])
  have hNq : nextPass D (D.opp (turnDart o p)) ≠ D.opp (turnDart o p) := by
    intro h
    rw [nextPass_apply] at h
    exact edge_ne_opp_of_isPlanar hD (D.opp (D.opp (turnDart o p))) (by rw [h, D.opp_opp])
  have hTq : turnDart o (D.opp (turnDart o p)) = D.opp p := by
    rw [turnDart_eq_smooth o hqo, hq1]
    exact smooth_orientedState_eq_opp o p.1 hq1 rfl hpq.symm (hpo.trans hqo.symm)
  have hpo' : o.out (D.opp p) = true := by rw [o.out_opp, hpo]; rfl
  rw [resolveLoops_orientedState_of_out o hpq hq1 hpo hqo hNp]
  have h2 : (Finset.univ.filter fun a : Arc D o => (netOf D o).hit a = p.1 ∧
      (netOf D o).turn a ≠ a ∧ (netOf D o).hit ((netOf D o).turn a) = p.1 ∧
      (netOf D o).turn ((netOf D o).turn a) = a) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro a - ⟨h1, h2, h3, -⟩
    exact edge_turnDart_fst_ne o hD a.2 (fun e => h2 (Subtype.ext e)) (h3.trans h1.symm)
  have h1 : ∀ a : Arc D o, ((netOf D o).hit a = p.1 ∧ (netOf D o).turn a = a) ↔
      (a = ⟨turnDart o p, hu⟩ ∧ nextPass D (D.opp (turnDart o p)) = p) ∨
        (a = ⟨D.opp p, hpo'⟩ ∧ nextPass D p = D.opp (turnDart o p)) := by
    intro a
    have hao : o.out (D.edge a.1) = false := by rw [o.out_edge, a.2]; rfl
    constructor
    · rintro ⟨ha, ht⟩
      have ht' : turnDart o (D.edge a.1) = a.1 := congrArg Subtype.val ht
      rcases eq_or_eq_of_out_eq o hq1 ha hpq (hqo.trans hpo.symm) (hao.trans hpo.symm) with h | h
      · left
        rw [h] at ht'
        refine ⟨Subtype.ext ht'.symm, ?_⟩
        rw [nextPass_apply, D.opp_opp, ht', h]
      · right
        rw [h, hTq] at ht'
        refine ⟨Subtype.ext ht'.symm, ?_⟩
        rw [nextPass_apply, ht', h]
    · rintro (⟨rfl, hn⟩ | ⟨rfl, hn⟩)
      · rw [nextPass_apply, D.opp_opp] at hn
        refine ⟨congrArg Prod.fst hn, Subtype.ext ?_⟩
        change turnDart o (D.edge (turnDart o p)) = turnDart o p
        rw [hn]
      · rw [nextPass_apply] at hn
        refine ⟨(congrArg Prod.fst hn).trans hq1, Subtype.ext ?_⟩
        change turnDart o (D.edge (D.opp p)) = D.opp p
        rw [hn, hTq]
  have huv : (⟨turnDart o p, hu⟩ : Arc D o) ≠ ⟨D.opp p, hpo'⟩ := by
    intro h
    exact turnDart_ne_opp o p (congrArg Subtype.val h)
  unfold Net.loopCount
  rw [h2, Finset.card_empty, Nat.zero_div, add_zero, Finset.filter_congr (fun a _ => h1 a),
    card_filter_eq_or_eq huv]

/-- Every arc of the diagram that does not end at the smoothed crossing is the last arc of the
chain of an arc of the smoothed diagram. -/
theorem exists_spliceArc_eq (hD : D.IsPlanar) (e : Arc D o) (he : (netOf D o).hit e ≠ x) :
    ∃ a, spliceArc o x hI a = e := by
  obtain ⟨y, hy⟩ :=
    D.exists_resolveDart_eq (c := x) (b := D.orientedState o x) (u := D.edge e.1) he
  have hyo : o'.out ((D.resolve x (D.orientedState o x)).edge y) = true := by
    rw [o'.out_edge, hI.1 y, hy, o.out_edge, e.2]
    rfl
  refine ⟨⟨(D.resolve x (D.orientedState o x)).edge y, hyo⟩, Subtype.ext ?_⟩
  have h1 := edge_spliceArc o x hI hD ⟨(D.resolve x (D.orientedState o x)).edge y, hyo⟩
  rw [(D.resolve x (D.orientedState o x)).edge_edge, hy] at h1
  rw [← D.edge_edge (spliceArc o x hI ⟨_, hyo⟩).1, h1, D.edge_edge]

/-- **The numbering of the arcs of the smoothed diagram.**  A list of all arcs of a planar
diagram induces a list of all arcs of the smoothed diagram: the last arcs of the chains of the
arcs of the list that do not end at the smoothed crossing, in the order of the list. -/
theorem exists_map_spliceArc_eq (hD : D.IsPlanar) (ord : List (Arc D o)) (hord : ∀ a, a ∈ ord) :
    ∃ ord' : List (Arc (D.resolve x (D.orientedState o x)) o'), (∀ a, a ∈ ord') ∧
      ord'.map (spliceArc o x hI) =
        (ord.map ((netOf D o).last x)).filter fun e => decide ((netOf D o).hit e ≠ x) := by
  have hr : ((ord.map ((netOf D o).last x)).filter fun e => decide ((netOf D o).hit e ≠ x)) ∈
      Set.range (List.map (spliceArc o x hI)) := by
    rw [Set.range_list_map]
    intro e he
    exact exists_spliceArc_eq o x hI hD e (by simpa using (List.mem_filter.mp he).2)
  obtain ⟨ord', h⟩ := hr
  refine ⟨ord', fun a => ?_, h⟩
  have h1 : spliceArc o x hI a ∈ ord'.map (spliceArc o x hI) := by
    rw [h]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨resolveArc o x hI a, hord _, rfl⟩, ?_⟩
    have h2 := hit_spliceArc o x hI hD a
    have h3 : (netOf D o).hit (spliceArc o x hI a) ≠ x := by
      intro h4
      exact skip_ne x _ (h2.symm.trans h4)
    simpa using h3
  obtain ⟨a', ha', e⟩ := List.mem_map.mp h1
  rw [spliceArc_injective o x hI hD e] at ha'
  exact ha'

end Smoothing

end Template

end LinkPoly
