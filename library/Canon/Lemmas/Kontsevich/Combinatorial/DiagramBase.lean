/-
The components of a parenthesised diagram as the closed curves of its plat.
-/
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.StrandChord.PlatBase

/-!
# The components of a diagram on its edges

Following the components of a decomposed parenthesised diagram on its edges gives the closed
curves of its plat: all points of an edge lie on one component, the partner edges at a maximum and
at a minimum lie on the same component, and the pairs of bottom places of one edge on every
component are a family of base pairs of the plat.

* `Kontsevich.ParenthesizedDiagram.follows_strandsAlong`, `exists_follows`: the successor of a
  point.
* `Kontsevich.ParenthesizedDiagram.componentOf_eq_of_edge_eq`: an edge has one component.
* `Kontsevich.ParenthesizedDiagram.pairBelow`, `isBase_pairBelow`, `comp_edge`.
* `Kontsevich.ParenthesizedDiagram.exists_bottom`: the lowest point of every edge.
-/

open StrandChord (Plat.isUp Plat.partner Plat.slot Plat.rho)
open Diagram (Sliced.next Sliced.orbit Sliced.along)

namespace Kontsevich

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- A component with a point is followed from an end of a piece, entered in its direction, through
all pieces and back. -/
theorem exists_entrance (c : Fin k) (hne : D.walk c ≠ []) :
    ∃ (g : ℕ × Bool × ℕ) (m : ℕ),
      Diagram.Sliced.IsEnd D.rows g ∧ Sliced.along D.dirs g = true ∧
      (Sliced.next D.rows)^[m] g = g ∧
        D.walk c = (List.iterate (Sliced.next D.rows) g m).map Level.cutPoint := by
  obtain ⟨g, hga, hgw⟩ := D.walk_eq c
  change (Sliced.orbit D.rows g).map _ = _ at hgw
  obtain ⟨m, -, -, he, -⟩ := Diagram.Sliced.exists_orbitAux_eq_iterate D.rows g
    (Diagram.Sliced.numEnds D.rows) g
  change Sliced.orbit D.rows g = _ at he
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    refine ⟨m - 1, ?_⟩
    by_contra hm
    obtain rfl : m = 0 := by omega
    exact hne (by rw [← hgw, he]; rfl)
  have hg : Diagram.Sliced.IsEnd D.rows g :=
    D.isEnd_iff.2 (D.mem_cutPoints_of_mem_walk (c := c) (by rw [← hgw, he]; simp [List.iterate]))
  refine ⟨g, m + 1, hg, hga, ?_, by rw [← hgw, he]⟩
  have hclose := (hg.orbit_closed D.isSliced).2.2.2.1
  rw [he, List.getLast?_eq_getElem?] at hclose
  simp only [List.length_iterate, Nat.add_sub_cancel, List.getElem?_eq_getElem,
    Nat.lt_succ_self, List.getElem_iterate, Option.map_some, Option.some.injEq] at hclose
  rwa [Function.iterate_succ_apply']

/-- The list of a component runs from each point to the one that follows it, around. -/
theorem follows_strandsAlong (c : Fin k) (i : ℕ) (hi : i < (D.strandsAlong c).length) :
    D.Follows (D.strandsAlong c)[i]
      ((D.strandsAlong c)[(i + 1) % (D.strandsAlong c).length]'(Nat.mod_lt _ (by omega))) := by
  obtain ⟨g, m, hg, hga, hm, hw⟩ := D.exists_entrance c fun h => by simp [strandsAlong, h] at hi
  have hlen : (D.strandsAlong c).length = m := by simp [strandsAlong, hw]
  have hget : ∀ j (hj : j < (D.strandsAlong c).length),
      (D.strandsAlong c)[j].1 = Level.cutPoint ((Sliced.next D.rows)^[j] g) := by
    intro j hj
    simp [strandsAlong, hw]
  have halong : ∀ j, Sliced.along D.dirs ((Sliced.next D.rows)^[j] g) = true := by
    intro j
    induction j with
    | zero => exact hga
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (D.follows_next (hg.iterate_next D.isSliced j) ih).1
  refine (D.follows_next (hg.iterate_next D.isSliced i) (halong i)).2 _ _ (hget i hi) ?_
  rw [hget, ← Function.iterate_succ_apply' (f := Sliced.next D.rows)]
  congr 1
  rcases Nat.lt_or_ge (i + 1) m with h | h
  · rw [hlen, Nat.mod_eq_of_lt h]
  · obtain rfl : i + 1 = m := by omega
    rw [hlen, Nat.mod_self, hm]
    rfl

/-- Every point is followed by one on its component. -/
theorem exists_follows (s : D.Strand) :
    ∃ s', D.componentOf s' = D.componentOf s ∧ D.Follows s s' := by
  obtain ⟨i, hi, hs⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff s _).2 rfl)
  exact ⟨_, (D.mem_strandsAlong_iff _ _).1 (List.getElem_mem _),
    hs ▸ D.follows_strandsAlong (D.componentOf s) i hi⟩

/-- Two points of one edge at neighbouring cuts lie on one component. -/
theorem componentOf_eq_of_edge_eq_succ {s t : D.Strand} (he : D.edge t = D.edge s)
    (hl : t.1.1 = s.1.1 + 1) : D.componentOf t = D.componentOf s := by
  have hu : D.isUp t.1 = D.isUp s.1 := by rw [D.isUp_eq_isUp_edge, D.isUp_eq_isUp_edge, he]
  cases hs : D.isUp s.1
  · obtain ⟨s', hc, h⟩ := D.exists_follows s
    rcases h with ⟨h1, -, h3⟩ | ⟨h1, -⟩ | ⟨-, -, -, -, h5⟩
    · rw [hs, if_neg Bool.false_ne_true] at h3
      rw [← hc, D.edge_injective_level (s := t) (s' := s') (by omega) (by rw [he, h1])]
    · simp [hs] at h1
    · have := h5 t (Or.inl he)
      omega
  · obtain ⟨t', hc, h⟩ := D.exists_follows t
    rcases h with ⟨h1, -, h3⟩ | ⟨-, -, -, -, h5⟩ | ⟨h1, -⟩
    · rw [hu, hs, if_pos rfl] at h3
      rw [← hc, D.edge_injective_level (s := t') (s' := s) (by omega) (by rw [h1, he])]
    · have := h5 s (Or.inl he.symm)
      omega
    · simp [hu, hs] at h1

/-- A point that has a lower one on its edge has one just below it on that edge. -/
theorem exists_succ_of_edge_eq {s t : D.Strand} (he : D.edge t = D.edge s)
    (hlt : s.1.1 < t.1.1) : ∃ u : D.Strand, D.edge u = D.edge s ∧ u.1.1 = s.1.1 + 1 := by
  have ht := (D.mem_cutPoints_iff.1 t.2).1
  have hj : s.1.1 < D.levels.length := by omega
  have hne : ¬ D.levels[s.1.1].IsCupEnd s.1.2 := fun h => by
    have := (D.edge_cupEnd hj h).2 t he
    omega
  have hs := (D.mem_cutPoints_iff.1 s.2).2
  obtain ⟨-, hq, -⟩ := Level.Shape.simpleThrough_row (Level.Shape.cutWidth_eq hj ▸ hs) hne
  obtain ⟨u, hu⟩ : ∃ u : D.Strand, u.1 = (s.1.1 + 1, D.levels[s.1.1].thru s.1.2) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨show s.1.1 + 1 < D.levels.length by omega,
        D.chained.below_eq hj ▸ hq⟩⟩, rfl⟩
  exact ⟨u, D.edge_thru hj hne (by rw [hu]) (by rw [hu]), by rw [hu]⟩

/-- **An edge lies on one component.** -/
theorem componentOf_eq_of_edge_eq {s t : D.Strand} (he : D.edge t = D.edge s) :
    D.componentOf t = D.componentOf s := by
  have key : ∀ n, ∀ a b : D.Strand, b.1.1 = a.1.1 + n → D.edge b = D.edge a →
      D.componentOf b = D.componentOf a := by
    intro n
    induction n with
    | zero => exact fun a b h h' => by rw [D.edge_injective_level (s := b) (s' := a) (by omega) h']
    | succ n ih =>
      intro a b h h'
      obtain ⟨u, hu, hl⟩ := D.exists_succ_of_edge_eq h' (by omega)
      rw [ih u b (by omega) (by rw [h', hu]), D.componentOf_eq_of_edge_eq_succ hu hl]
  rcases le_total s.1.1 t.1.1 with h | h
  · exact key (t.1.1 - s.1.1) s t (by omega) he
  · exact (key (s.1.1 - t.1.1) t s (by omega) he.symm).symm

/-- Every pair of ended edges has ended at some minimum. -/
theorem exists_cup_of_slot {m : ℕ} (hm : m < D.maxima) :
    ∃ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j] = .cup t i (hi := hi) ∧ D.dead j = m := by
  suffices ∀ J ≤ D.levels.length, m < D.dead J →
      ∃ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
        D.levels[j] = .cup t i (hi := hi) ∧ D.dead j = m from
    this _ le_rfl (by rw [D.dead_length]; exact hm)
  intro J
  induction J with
  | zero => intro _ h; simp [dead, Level.Shape.deadAt_zero] at h
  | succ J ih =>
    intro hJ h
    by_cases h' : m < D.dead J
    · exact ih (by omega) h'
    · have hJ' : J < D.levels.length := hJ
      have hd : D.dead (J + 1) = D.levels[J].deadBelow (D.dead J) :=
        Level.Shape.deadAt_succ D.levels 0 J hJ'
      cases hl : D.levels[J] with
      | @cup t i hp =>
        simp only [hl, Level.Shape.deadBelow] at hd
        exact ⟨J, hJ', t, i, hp, hl, by omega⟩
      | crossing => simp only [hl, Level.Shape.deadBelow] at hd; omega
      | cap => simp only [hl, Level.Shape.deadBelow] at hd; omega
      | move => simp only [hl, Level.Shape.deadBelow] at hd; omega

/-- The lowest point of every edge. -/
theorem exists_bottom (x : Fin (2 * D.maxima)) :
    ∃ s : D.Strand, D.edge s = D.platPerm x ∧
      ∀ z, D.edge z = D.edge s → z.1.1 ≤ s.1.1 := by
  obtain ⟨j, hj, t, i, hi, hl, hd⟩ := D.exists_cup_of_slot (Plat.slot x).isLt
  rw [StrandChord.Plat.val_slot] at hd
  have hw := Level.Shape.cutWidth_eq hj
  obtain ⟨-, -, -, -, hcup⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  have hfl := hcup t i hi hl
  rw [hl] at hw
  obtain ⟨e1, -⟩ := Level.Shape.width_cup t i hi
  obtain ⟨p, hp', hpu⟩ : ∃ p, (p = i ∨ p = i + 1) ∧ D.isUp (j, p) = Plat.isUp x := by
    by_cases h : D.isUp (j, i) = Plat.isUp x
    · exact ⟨i, Or.inl rfl, h⟩
    · refine ⟨i + 1, Or.inr rfl, ?_⟩
      show (D.dirs.getD j []).getD (i + 1) false = _
      rw [hfl]
      change _ ≠ _ at h
      simp only [isUp] at h
      revert h
      cases (D.dirs.getD j []).getD i false <;> cases Plat.isUp x <;> simp
  obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (j, p) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj, by simp only; omega⟩⟩, rfl⟩
  obtain ⟨⟨y, hy, hye⟩, hlow⟩ := D.edge_cupEnd (s := s) (by rw [hs]; exact hj)
    (by simp only [hs, hl]; exact hp')
  refine ⟨s, ?_, hlow⟩
  rw [hye]
  congr 1
  apply Fin.ext
  simp only [hs, hpu, StrandChord.Plat.isUp, decide_eq_true_eq] at hy
  split_ifs at hy with h <;> omega

/-- Every edge has a point. -/
theorem exists_edge_eq (e : Fin (2 * D.maxima)) : ∃ s : D.Strand, D.edge s = e := by
  obtain ⟨s, hs, -⟩ := D.exists_bottom (D.platPerm.symm e)
  exact ⟨s, by rw [hs, Equiv.apply_symm_apply]⟩

/-- The partner over a maximum of an edge directed upwards lies on its component. -/
theorem componentOf_partner {s t : D.Strand} (hu : D.isUp s.1 = true)
    (ht : D.edge t = Plat.partner (D.edge s)) : D.componentOf t = D.componentOf s := by
  induction hn : s.1.1 using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨s', hc, h⟩ := D.exists_follows s
    rcases h with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4, -⟩ | ⟨h1, -⟩
    · rw [hu, if_pos rfl] at h3
      rw [← hc]
      exact ih s'.1.1 (by omega) (by rw [h2, hu]) (by rw [ht, h1]) rfl
    · rw [← hc]
      exact D.componentOf_eq_of_edge_eq (by rw [ht, h4])
    · simp [hu] at h1

/-- The partner under a minimum of an edge directed downwards lies on its component. -/
theorem componentOf_cupPartner {s t : D.Strand} (hd : D.isUp s.1 = false)
    (ht : D.edge t = D.platPerm (Plat.partner (D.platPerm.symm (D.edge s)))) :
    D.componentOf t = D.componentOf s := by
  induction hn : D.levels.length - s.1.1 using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨s', hc, h⟩ := D.exists_follows s
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨-, -, -, h4, -⟩
    · rw [hd, if_neg Bool.false_ne_true] at h3
      have := (D.mem_cutPoints_iff.1 s'.2).1
      rw [← hc]
      exact ih (D.levels.length - s'.1.1) (by omega) (by rw [h2, hd]) (by rw [ht, h1]) rfl
    · simp [hd] at h1
    · rw [← hc]
      exact D.componentOf_eq_of_edge_eq (by rw [ht, h4])

/-- The pair of bottom places of the edge through a point. -/
noncomputable def pairBelow (s : D.Strand) : Fin D.maxima :=
  Plat.slot (D.platPerm.symm (D.edge s))

/-- The edge through a point starts at the place of its direction in its pair of bottom
places. -/
theorem symm_edge (s : D.Strand) :
    D.platPerm.symm (D.edge s) =
      if D.isUp s.1 then StrandChord.Plat.even (D.pairBelow s)
      else StrandChord.Plat.odd (D.pairBelow s) := by
  have h := StrandChord.Plat.val_symm_mod_two D.platPerm_mod_two (D.edge s)
  rw [D.isUp_eq_isUp_edge]
  by_cases hu : Plat.isUp (D.edge s) = true
  · rw [if_pos hu, pairBelow, StrandChord.Plat.even_slot]
    simp only [StrandChord.Plat.isUp, decide_eq_true_eq] at hu
    omega
  · rw [if_neg hu, pairBelow, StrandChord.Plat.odd_slot]
    simp only [StrandChord.Plat.isUp, decide_eq_true_eq] at hu
    omega

/-- Following a strand keeps the pair of bottom places or moves it along the closed curve. -/
theorem Follows.pairBelow {D : ParenthesizedDiagram k} {s s' : D.Strand} (h : D.Follows s s') :
    D.pairBelow s' = D.pairBelow s ∨ D.pairBelow s' = Plat.rho D.platPerm (D.pairBelow s) := by
  rcases h with ⟨h1, -⟩ | ⟨hu, -, -, h4, -⟩ | ⟨hd, -, -, h4, -⟩
  · exact Or.inl (by simp only [ParenthesizedDiagram.pairBelow, h1])
  · refine Or.inr ?_
    have hs := D.symm_edge s
    rw [hu, if_pos rfl, Equiv.symm_apply_eq] at hs
    unfold ParenthesizedDiagram.pairBelow StrandChord.Plat.rho at *
    rw [h4, ← hs]
  · refine Or.inl ?_
    have hs := D.symm_edge s
    rw [hd, if_neg Bool.false_ne_true] at hs
    simp only [ParenthesizedDiagram.pairBelow] at hs ⊢
    rw [h4, Equiv.symm_apply_apply]
    conv_lhs => rw [hs, StrandChord.Plat.partner_odd, StrandChord.Plat.slot_even]

/-- The pairs on a component follow one another along the closed curve. -/
theorem exists_iterate_pairBelow {s t : D.Strand} (h : D.componentOf t = D.componentOf s) :
    ∃ m, (Plat.rho D.platPerm)^[m] (D.pairBelow s) = D.pairBelow t := by
  obtain ⟨i, hi, hs⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff s _).2 h.symm)
  obtain ⟨j, hj, ht⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff t _).2 rfl)
  have key : ∀ n, ∀ hn : (i + n) % (D.strandsAlong (D.componentOf t)).length <
      (D.strandsAlong (D.componentOf t)).length,
      ∃ m, (Plat.rho D.platPerm)^[m] (D.pairBelow s) =
        D.pairBelow (D.strandsAlong (D.componentOf t))[(i + n) %
          (D.strandsAlong (D.componentOf t)).length] := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hi, hs]
      rfl
    | succ n ih =>
      intro _
      obtain ⟨m, hm⟩ := ih (Nat.mod_lt _ (by omega))
      have h := (D.follows_strandsAlong _ ((i + n) % (D.strandsAlong (D.componentOf t)).length)
        (Nat.mod_lt _ (by omega))).pairBelow
      simp only [Nat.mod_add_mod, ← Nat.add_assoc] at h ⊢
      rcases h with h | h
      · exact ⟨m, by rw [hm, h]⟩
      · exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, h]⟩
  obtain ⟨m, hm⟩ := key (j + (D.strandsAlong (D.componentOf t)).length - i)
    (Nat.mod_lt _ (by omega))
  refine ⟨m, hm.trans ((congrArg D.pairBelow ?_).trans (congrArg D.pairBelow ht))⟩
  congr 1
  rw [show i + (j + (D.strandsAlong (D.componentOf t)).length - i) =
      j + (D.strandsAlong (D.componentOf t)).length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

/-- Points over one pair of bottom places lie on one component. -/
theorem componentOf_eq_of_pairBelow_eq {s t : D.Strand} (h : D.pairBelow t = D.pairBelow s) :
    D.componentOf t = D.componentOf s := by
  have aux : ∀ {a b : D.Strand}, D.pairBelow b = D.pairBelow a → D.isUp a.1 = false →
      D.isUp b.1 = true → D.componentOf b = D.componentOf a := by
    intro a b hab ha hb
    refine D.componentOf_cupPartner ha ?_
    have e := D.symm_edge a
    have e' := D.symm_edge b
    rw [ha, if_neg Bool.false_ne_true] at e
    rw [hb, if_pos rfl, hab, Equiv.symm_apply_eq] at e'
    rw [e, StrandChord.Plat.partner_odd, e']
  cases ht : D.isUp t.1 <;> cases hs : D.isUp s.1
  · exact D.componentOf_eq_of_edge_eq (D.platPerm.symm.injective
      (by rw [D.symm_edge, D.symm_edge, h, ht, hs]))
  · exact (aux h.symm ht hs).symm
  · exact aux h hs ht
  · exact D.componentOf_eq_of_edge_eq (D.platPerm.symm.injective
      (by rw [D.symm_edge, D.symm_edge, h, ht, hs]))

/-- Pairs along a closed curve lie on one component. -/
theorem componentOf_eq_of_iterate {s t : D.Strand} (m : ℕ)
    (h : D.pairBelow t = (Plat.rho D.platPerm)^[m] (D.pairBelow s)) :
    D.componentOf t = D.componentOf s := by
  induction m generalizing t with
  | zero => exact D.componentOf_eq_of_pairBelow_eq h
  | succ m ih =>
    set j := (Plat.rho D.platPerm)^[m] (D.pairBelow s) with hj
    obtain ⟨a, ha⟩ := D.exists_edge_eq (D.platPerm (StrandChord.Plat.even j))
    obtain ⟨b, hb⟩ := D.exists_edge_eq (Plat.partner (D.edge a))
    have hau : D.isUp a.1 = true := by
      rw [D.isUp_eq_isUp_edge, ha, StrandChord.Plat.isUp_apply D.platPerm_mod_two,
        StrandChord.Plat.isUp_even]
    have hja : D.pairBelow a = j := by
      rw [pairBelow, ha, Equiv.symm_apply_apply, StrandChord.Plat.slot_even]
    have hjb : D.pairBelow b = Plat.rho D.platPerm j := by
      rw [pairBelow, hb, ha]
      rfl
    rw [D.componentOf_eq_of_pairBelow_eq (s := b) (t := t)
      (by rw [h, hjb, Function.iterate_succ_apply']), D.componentOf_partner hau hb]
    exact ih hja

/-- **The components are the closed curves of the plat.**  A point `p c` on every component
gives base pairs. -/
theorem isBase_pairBelow (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) :
    StrandChord.Plat.IsBase D.platPerm fun c => D.pairBelow (p c) := by
  refine ⟨D.platPerm_mod_two, fun j => ?_⟩
  obtain ⟨s, hs⟩ := D.exists_edge_eq (D.platPerm (StrandChord.Plat.even j))
  have hj : D.pairBelow s = j := by
    rw [pairBelow, hs, Equiv.symm_apply_apply, StrandChord.Plat.slot_even]
  obtain ⟨m, hm⟩ := D.exists_iterate_pairBelow (hp (D.componentOf s)).symm
  refine ⟨D.componentOf s, ⟨m, hm.trans hj⟩, ?_⟩
  rintro c ⟨m', hm'⟩
  rw [← hp c]
  exact (D.componentOf_eq_of_iterate m' (hj.trans hm'.symm)).symm

/-- The closed curve of an edge is the component of its points. -/
theorem comp_edge (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) (s : D.Strand) :
    (D.isBase_pairBelow p hp).comp (D.edge s) = D.componentOf s :=
  (D.isBase_pairBelow p hp).edgeComp_eq (D.exists_iterate_pairBelow (hp (D.componentOf s)).symm)

end ParenthesizedDiagram

end Kontsevich
