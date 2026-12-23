import Canon.Jacobi.SetLegs
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Lattice

/-!
# Reordering the legs at one site: lemmas

Reordering the legs of one site of a Jacobi diagram on a skeleton is compatible with the surgeries
that enter the relations of the spaces of diagrams, and with the identification of diagrams.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- Two diagrams with the same vertices, legs and graph and with equal lists of legs are equal. -/
theorem mk_legs_congr {V L : Type} {iV : Fintype V} {dV : DecidableEq V} {iL : Fintype L}
    {dL : DecidableEq L} (graph : Diagram V L) {legs legs' : S → List L} (h : legs = legs')
    (h1 : ∀ s, (legs s).Nodup) (h2 : ∀ s t, s ≠ t → (legs s).Disjoint (legs t))
    (h3 : ∀ l, ∃ s, l ∈ legs s) (h4 : ∀ v : V, ∃ l : L, graph.Linked (Sum.inl v) (Sum.inr l))
    (h1' : ∀ s, (legs' s).Nodup) (h2' : ∀ s t, s ≠ t → (legs' s).Disjoint (legs' t))
    (h3' : ∀ l, ∃ s, l ∈ legs' s) :
    (@TangleDiagram.mk S V L iV dV iL dL graph legs h1 h2 h3 h4 : TangleDiagram S) =
      @TangleDiagram.mk S V L iV dV iL dL graph legs' h1' h2' h3' h4 := by
  subst h
  rfl

theorem reorder_of_not_perm (D : TangleDiagram S) {s : S} {l : List D.L}
    (h : ¬ l.Perm (D.legs s)) : D.reorder s l = D.legs s :=
  if_neg h

theorem map_eq_self {α : Type*} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

variable [DecidableEq S]

@[simp]
theorem setLegs_legs_self (D : TangleDiagram S) {s : S} {l : List D.L}
    (h : l.Perm (D.legs s)) : (D.setLegs s l).legs s = l := by
  change Function.update D.legs s (D.reorder s l) s = l
  rw [Function.update_self, D.reorder_of_perm h]

theorem setLegs_legs_of_ne (D : TangleDiagram S) {s t : S} (l : List D.L) (h : t ≠ s) :
    (D.setLegs s l).legs t = D.legs t := by
  change Function.update D.legs s (D.reorder s l) t = D.legs t
  rw [Function.update_of_ne h]

/-- Listing the legs at `s` in their own order changes nothing. -/
theorem setLegs_self (D : TangleDiagram S) (s : S) : D.setLegs s (D.legs s) = D := by
  cases D
  simp only [setLegs, reorder, List.Perm.refl, if_true, Function.update_eq_self]

omit [DecidableEq S] in
theorem reorder_map (D : TangleDiagram S) (s : S) (l : List D.L) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).reorder s (l.map σ) = (D.reorder s l).map σ := by
  have key : ((l.map σ).Perm ((D.legs s).map σ)) ↔ l.Perm (D.legs s) :=
    List.map_perm_map_iff σ.injective
  by_cases h : l.Perm (D.legs s)
  · rw [D.reorder_of_perm h]
    exact (D.permLegs σ).reorder_of_perm (key.mpr h)
  · rw [D.reorder_of_not_perm h]
    exact (D.permLegs σ).reorder_of_not_perm (fun h' => h (key.mp h'))

/-- Renaming the legs commutes with reordering the legs at a site. -/
theorem setLegs_permLegs (D : TangleDiagram S) (s : S) (l : List D.L) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).setLegs s (l.map σ) = (D.setLegs s l).permLegs σ := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  by_cases h : t = s
  · subst h
    rw [Function.update_self]
    refine (reorder_map D t l σ).trans ?_
    change _ = List.map σ (Function.update D.legs t (D.reorder t l) t)
    rw [Function.update_self]
  · rw [Function.update_of_ne h]
    change _ = List.map σ (Function.update D.legs s (D.reorder s l) t)
    rw [Function.update_of_ne h]
    rfl

/-- Exchanging two neighbours in the list of the legs at a site. -/
theorem setLegs_permLegs_swap (D : TangleDiagram S) (s : S) {a b : List D.L} {p q : D.L}
    (h : (a ++ p :: q :: b).Perm (D.legs s)) :
    (D.setLegs s (a ++ p :: q :: b)).permLegs (Equiv.swap p q) =
      D.setLegs s (a ++ q :: p :: b) := by
  have hnd : (a ++ p :: q :: b).Nodup := h.nodup_iff.mpr (D.legs_nodup s)
  have hp : p ∈ D.legs s := h.mem_iff.mp (by simp)
  have hq : q ∈ D.legs s := h.mem_iff.mp (by simp)
  have h' : (a ++ q :: p :: b).Perm (D.legs s) :=
    ((List.Perm.swap p q b).append_left a).trans h
  refine mk_legs_congr _ (funext fun t => ?_) ..
  by_cases ht : t = s
  · subst ht
    change List.map (Equiv.swap p q) (Function.update D.legs t (D.reorder t _) t) = _
    rw [Function.update_self, Function.update_self, D.reorder_of_perm h, D.reorder_of_perm h']
    have ha : ∀ x ∈ a, Equiv.swap p q x = x := by
      intro x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact (List.nodup_append.mp hnd).2.2 x hx x (by simp) rfl
      · rintro rfl
        exact (List.nodup_append.mp hnd).2.2 x hx x (by simp) rfl
    have hb : ∀ x ∈ b, Equiv.swap p q x = x := by
      intro x hx
      have hnd' := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons, List.nodup_cons] at hnd'
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hnd'.1 (List.mem_cons_of_mem _ hx)
      · rintro rfl
        exact hnd'.2.1 hx
    rw [List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, map_eq_self ha, map_eq_self hb]
  · change List.map (Equiv.swap p q) (Function.update D.legs s (D.reorder s _) t) = _
    rw [Function.update_of_ne ht, Function.update_of_ne ht]
    have hfix : ∀ x ∈ D.legs t, Equiv.swap p q x = x := by
      intro x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact D.legs_disjoint t s ht hx hp
      · rintro rfl
        exact D.legs_disjoint t s ht hx hq
    rw [map_eq_self hfix]

/-- The leg `x` as a leg of a diagram in which the leg `q` has been merged into another leg. -/
def keepLeg (D : TangleDiagram S) (q x : D.L) : Option {l : D.L // l ≠ q} :=
  if h : x ≠ q then some ⟨x, h⟩ else none

omit [DecidableEq S] in
theorem keepLeg_self (D : TangleDiagram S) (q : D.L) : D.keepLeg q q = none := by
  simp [keepLeg]

omit [DecidableEq S] in
theorem keepLeg_val (D : TangleDiagram S) {q : D.L} (x : {l : D.L // l ≠ q}) :
    D.keepLeg q x.1 = some x := by
  simp [keepLeg, x.2]

omit [DecidableEq S] in
theorem filterMap_keepLeg_map_val (D : TangleDiagram S) {q : D.L} (l : List {l : D.L // l ≠ q}) :
    (l.map Subtype.val).filterMap (D.keepLeg q) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.filterMap_cons, keepLeg_val, ih]

omit [DecidableEq S] in
/-- On a list without `q`, dropping `q` is a renaming of the legs. -/
theorem filterMap_keepLeg_eq_map (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {l : List D.L}
    (hl : q ∉ l) :
    l.filterMap (D.keepLeg q) =
      l.map fun x => if h : x ≠ q then (⟨x, h⟩ : {l : D.L // l ≠ q}) else ⟨p, hpq⟩ := by
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun x hx => ?_
  have hxq : x ≠ q := fun h => hl (h ▸ hx)
  simp [keepLeg, hxq]

omit [DecidableEq S] in
/-- In a list without repetitions, the entries other than `q` are the list with `q` erased. -/
theorem map_val_filterMap_keepLeg (D : TangleDiagram S) {q : D.L} {l : List D.L}
    (hl : l.Nodup) : (l.filterMap (D.keepLeg q)).map Subtype.val = l.erase q := by
  rw [hl.erase_eq_filter, List.map_filterMap, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun x _ => ?_
  by_cases hx : x = q <;> simp [keepLeg, hx, Option.guard]

omit [DecidableEq S] in
/-- A list without repetitions that contains `q` is a reordering of `q` followed by the other
entries. -/
theorem cons_filterMap_keepLeg_perm (D : TangleDiagram S) {q : D.L} {l : List D.L} (hq : q ∈ l)
    (hl : l.Nodup) : (q :: (l.filterMap (D.keepLeg q)).map Subtype.val).Perm l := by
  rw [map_val_filterMap_keepLeg D hl]
  exact (List.perm_cons_erase hq).symm

/-- The diagram in which the leg `q` is merged into the leg `p` and the remaining legs at the site
`s` are listed in the order `m`. -/
def fuseSetLegs (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q)
    (m : List {l : D.L // l ≠ q}) : TangleDiagram S :=
  (D.fuse p q hpq).setLegs s m

/-- Merging two legs commutes with reordering the legs at a site. -/
theorem setLegs_fuse (D : TangleDiagram S) (s : S) {l : List D.L} (hl : l.Perm (D.legs s))
    (p q : D.L) (hpq : p ≠ q) :
    (D.setLegs s l).fuse p q hpq = D.fuseSetLegs s p q hpq (l.filterMap (D.keepLeg q)) := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  by_cases h : t = s
  · subst h
    rw [Function.update_self]
    refine Eq.trans ?_ ((D.fuse p q hpq).reorder_of_perm (hl.filterMap _)).symm
    change List.filterMap _ (Function.update D.legs t (D.reorder t l) t) = _
    rw [Function.update_self, D.reorder_of_perm hl]
    rfl
  · rw [Function.update_of_ne h]
    change List.filterMap _ (Function.update D.legs s (D.reorder s l) t) = _
    rw [Function.update_of_ne h]
    rfl

/-- An identification of two diagrams for the kinds `κ`, at a site `s` whose legs are unordered,
gives identifications, for kinds `κ'` that agree with `κ` away from `s`, of the diagrams in which
the legs at `s` are listed in corresponding orders. -/
theorem Iso.exists_setLegs {κ κ' : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    ∃ g : D.L ≃ E.L, (E.legs s).Perm ((D.legs s).map g) ∧
      ∀ l : List D.L, l.Perm (D.legs s) → Iso κ' (D.setLegs s l) (E.setLegs s (l.map g)) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hperm : (E.legs s).Perm ((D.legs s).map g) := by
    have := hlegs s
    rcases hs with hs | hs <;> rw [hs] at this <;> exact this
  refine ⟨g, hperm, fun l hl => ⟨f, g, hgraph, fun t => ?_⟩⟩
  have hl' : (l.map g).Perm (E.legs s) := (hl.map g).trans hperm.symm
  by_cases ht : t = s
  · subst ht
    rw [setLegs_legs_self D hl, setLegs_legs_self E hl']
    cases κ' t
    · rfl
    · exact List.IsRotated.refl _
    · exact List.Perm.refl _
    · exact List.Perm.refl _
  · rw [hκ t ht, setLegs_legs_of_ne D l ht, setLegs_legs_of_ne E _ ht]
    exact hlegs t

/-- At a circle, moving the first leg to the end of the list gives an identified diagram. -/
theorem Iso.setLegs_rotate {κ : S → SiteKind} (D : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.circle) {x : D.L} {l : List D.L} (h : (x :: l).Perm (D.legs s)) :
    Iso κ (D.setLegs s (x :: l)) (D.setLegs s (l ++ [x])) := by
  have h' : (l ++ [x]).Perm (D.legs s) := (List.perm_append_singleton x l).trans h
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun t => ?_⟩
  · have : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L)
        = Equiv.refl _ := by
      ext y; rcases y with ⟨v, i⟩ | y <;> rfl
    change D.graph = D.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
    rw [this, Diagram.map_refl]
  · by_cases ht : t = s
    · subst ht
      have e1 : (D.setLegs t (x :: l)).legs t = x :: l := setLegs_legs_self D h
      have e2 : (D.setLegs t (l ++ [x])).legs t = l ++ [x] := setLegs_legs_self D h'
      rw [hs]
      change List.IsRotated (α := D.L) ((D.setLegs t (l ++ [x])).legs t)
        (List.map id ((D.setLegs t (x :: l)).legs t))
      rw [e1, e2, List.map_id]
      exact List.IsRotated.symm ⟨1, by rw [List.rotate_cons_succ, List.rotate_zero]⟩
    · have e : (D.setLegs s (l ++ [x])).legs t =
          ((D.setLegs s (x :: l)).legs t).map (Equiv.refl D.L) := by
        rw [setLegs_legs_of_ne D _ ht, setLegs_legs_of_ne D _ ht]
        exact (List.map_id _).symm
      rw [e]
      cases κ t
      · rfl
      · exact List.IsRotated.refl _
      · exact List.Perm.refl _
      · exact List.Perm.refl _

/-- At a circle, listing the legs in an order that differs from theirs by a rotation gives an
identified diagram. -/
theorem Iso.setLegs_of_isRotated {κ : S → SiteKind} (D : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.circle) {l : List D.L} (hl : l.Perm (D.legs s))
    (hr : l.IsRotated (D.legs s)) : Iso κ D (D.setLegs s l) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun t => ?_⟩
  · have : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L)
        = Equiv.refl _ := by
      ext y; rcases y with ⟨v, i⟩ | y <;> rfl
    change D.graph = D.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
    rw [this, Diagram.map_refl]
  · by_cases ht : t = s
    · subst ht
      have e1 : (D.setLegs t l).legs t = l := setLegs_legs_self D hl
      rw [hs]
      change List.IsRotated (α := D.L) ((D.setLegs t l).legs t) (List.map id (D.legs t))
      rw [e1, List.map_id]
      exact hr
    · have e : (D.setLegs s l).legs t = (D.legs t).map (Equiv.refl D.L) := by
        rw [setLegs_legs_of_ne D _ ht]
        exact (List.map_id _).symm
      rw [e]
      cases κ t
      · rfl
      · exact List.IsRotated.refl _
      · exact List.Perm.refl _
      · exact List.Perm.refl _

/-- Two lists with at most two entries that are reorderings of each other differ by a
rotation. -/
theorem isRotated_of_perm_of_length_le_two {α : Type*} {l l' : List α} (h : l.Perm l')
    (hn : l'.length ≤ 2) : l.IsRotated l' := by
  match l', hn, h with
  | [], _, h => rw [List.perm_nil.mp h]
  | [a], _, h => rw [List.perm_singleton.mp h]
  | [a, b], _, h =>
    rcases List.perm_pair.mp h with rfl | rfl
    · exact List.IsRotated.refl _
    · exact ⟨1, rfl⟩

/-- A list with at most one entry has no other reordering. -/
theorem eq_of_perm_of_length_le_one {α : Type*} {l l' : List α} (h : l.Perm l')
    (hn : l'.length ≤ 1) : l = l' := by
  match l', hn, h with
  | [], _, h => exact List.perm_nil.mp h
  | [a], _, h => exact List.perm_singleton.mp h

end TangleDiagram

end Jacobi
