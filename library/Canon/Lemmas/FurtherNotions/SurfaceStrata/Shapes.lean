/-
The items of a list, sorted by the components of a surface.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Canon.Lemmas.FurtherNotions.SurfaceStrata.CyclicWord
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reading

/-!
# Lists sorted by components

A list that satisfies the conditions on lists of cells consists of the items of discs and annuli,
of edges between their special points, and of the marked open boundaries.

## Main definitions

* `FurtherNotions.SurfaceStrata.Shape`: a disc or an annulus with special points on its outer circle.
* `FurtherNotions.SurfaceStrata.Sorting`: the items of a list, sorted by discs and annuli.

## Main results

* `FurtherNotions.SurfaceStrata.exists_sorting`: every list can be sorted.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {l : CellList α β}

/-- The letters of special points on free boundaries. -/
abbrev letters (w : List (ℕ × L)) : List (ℕ × Option L) := w.map fun p => (p.1, some p.2)

/-- A disc or an annulus with special points on its outer circle, in the positive direction from
`1`. -/
structure Shape (β : OpenClosedBoundary L) where
  /-- The numbers of the special points with the branes that follow them. -/
  word : List (ℕ × L)
  /-- Whether the first special point is `1`. -/
  marked : Bool
  /-- The brane that follows `1` on the outer circle, if `1` is not a special point. -/
  outer : L
  /-- The brane of the inner circle, if it is a free boundary. -/
  inner : L
  /-- The closed boundary of an annulus, if there is one. -/
  annulus : Option (Option (Fin β.numClosed))

/-- Items in any order. -/
abbrev Items (α β : OpenClosedBoundary L) : Type _ :=
  Multiset (CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))

/-- The items by which a disc or an annulus is listed. -/
inductive Shape.ListedBy : Shape β → CellList α β → Prop
  | freeDisc (b : L) : ListedBy ⟨[], false, b, b, none⟩ [.freeDisc b]
  | disc (p w) : ListedBy ⟨p :: w, true, p.2, p.2, none⟩ [.disc (letters (p :: w))]
  | annulus (c p w) :
      ListedBy ⟨p :: w, true, p.2, p.2, some (some c)⟩ [.annulus c (letters (p :: w))]
  | freeAnnulus {c b w p q x} (hw : ∀ r ∈ w.getLast?, r.2 = b) (hx : Joins x p q) :
      ListedBy ⟨w, false, b, b, some (some c)⟩
        [.annulus c ((p, some b) :: letters w), x, .disc [(q, some b)]]
  | exceptional {b b' p q x} (hx : Joins x p q) :
      ListedBy ⟨[], false, b, b', some none⟩ [.disc [(p, some b), (q, some b')], x]

/-- The items of a list, sorted by discs and annuli. -/
structure Sorting (l : CellList α β) where
  /-- The number of discs and annuli. -/
  pieces : ℕ
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The discs and annuli. -/
  shape : Fin pieces → Shape β
  /-- Their items. -/
  items : Fin pieces → CellList α β
  /-- The ends of the edges between them. -/
  edge : Fin nodes → ℕ × ℕ
  /-- The slots of the incoming boundaries. -/
  slotIn : Fin α.numOpen → ℕ
  /-- The slots of the outgoing boundaries. -/
  slotOut : Fin β.numOpen → ℕ
  listedBy : ∀ k, (shape k).ListedBy (items k)
  three_le : ∀ k, (shape k).annulus = none → ∀ i, (edge i).1 ∈ (shape k).word.map Prod.fst ∨
    (edge i).2 ∈ (shape k).word.map Prod.fst → 3 ≤ (shape k).word.length
  eq_sum : (l : Items α β) = ∑ k, (items k : Items α β) + ∑ i, {.edge (edge i).1 (edge i).2} +
    ∑ o, {.openIn o (slotIn o)} + ∑ o, {.openOut o (slotOut o)}

section Existence

/-- In a list without incoming circles every letter has a brane. -/
theorem exists_letters (hα : α.numClosed = 0) (h : l.IsNodal) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) : ∃ w, letters w = x.word := by
  have : x.word ∈ range (List.map fun p : ℕ × L => (p.1, some p.2)) := by
    rw [range_list_map]
    rintro ⟨a, b⟩ hp
    have := h.labelAfter_ne_none hα (a := a) (List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, hx, hp⟩))
    rw [CellList.labelAfter_eq h.nodup_slots hx hp] at this
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨(a, b), rfl⟩
  exact this

/-- The brane before a slot of a word is the previous letter. -/
theorem labelBefore_word (h : l.IsNodal) {x : CellItem L _ _ _ _} (hx : x ∈ l) {w : List (ℕ × L)}
    (hw : x.word = letters w) (b : L) {j : ℕ} (hj : j < w.length) :
    l.labelBefore w[j].1 = some (cyclicLetter (w.map Prod.snd) b (j - 1)) := by
  have hw' : x.word.map Prod.fst = w.map Prod.fst := by
    rw [hw, List.map_map]
    rfl
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (j - 1) % w.length :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have hlt : i < w.length := by
    have := Int.emod_lt_of_pos ((j : ℤ) - 1) (b := w.length) (by omega)
    omega
  have hmod : (i + 1) % w.length = j := by
    zify
    rw [hi, Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega)]
  have hnext : l.next w[i].1 = w[j].1 := by
    rw [CellList.next_apply_of_mem_word h.nodup_slots hx
      (hw' ▸ List.mem_map_of_mem (List.getElem_mem hlt)), hw']
    have := List.formPerm_apply_getElem _ (hw' ▸ CellItem.nodup_word h.nodup_slots hx) i
      (by simpa : i < (w.map Prod.fst).length)
    simpa [hmod] using this
  rw [← hnext, CellList.labelBefore_next, CellList.labelAfter_eq h.nodup_slots hx (v := some w[i].2)
    (by rw [hw]; exact List.mem_map_of_mem (List.getElem_mem hlt)), cyclicLetter, List.length_map,
    ← hi, Int.toNat_natCast, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]

/-- The components with an edge of their own are taken from a list one by one, until every disc that
an edge meets has three slots. -/
theorem exists_exceptional (hα : α.numClosed = 0) (h : l.IsSurface) (n : ℕ) :
    ∀ (G : List (CellList α β)) (r : Items α β), r.card = n → l = G.flatten + r →
      (∀ g ∈ G, ∃ C : Shape β, C.ListedBy g ∧ C.marked = false ∧ C.annulus ≠ none) →
      ∃ (G : List (CellList α β)) (r : Items α β), l = G.flatten + r ∧
        (∀ g ∈ G, ∃ C : Shape β, C.ListedBy g ∧ C.marked = false ∧ C.annulus ≠ none) ∧
        ∀ w, .disc w ∈ r → ∀ x ∈ r, ∀ p q, Joins x p q → q ∈ w.map Prod.fst → 3 ≤ w.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G r hn hl hG
  by_cases hr : ∀ w, .disc w ∈ r → ∀ x ∈ r, ∀ p q, Joins x p q → q ∈ w.map Prod.fst → 3 ≤ w.length
  · exact ⟨G, r, hl, hG, hr⟩
  suffices ∃ (g : CellList α β) (r' : Items α β), r = g + r' ∧ g ≠ [] ∧
      ∃ C : Shape β, C.ListedBy g ∧ C.marked = false ∧ C.annulus ≠ none by
    obtain ⟨g, r', rfl, hg, hg'⟩ := this
    refine ih _ ?_ (g :: G) r' rfl ?_ ?_
    · rw [← hn, Multiset.card_add, Multiset.coe_card]
      have := List.length_pos_iff.2 hg
      omega
    · rw [hl, List.flatten_cons, ← Multiset.coe_add]
      abel
    · exact List.forall_mem_cons.2 ⟨hg', hG⟩
  push Not at hr
  obtain ⟨w, hw, x, hx, p, q, hj, hq, hlen⟩ := hr
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hw
  have hx : x ∈ r := (Multiset.mem_cons.1 hx).resolve_left (by rintro rfl; simp [Joins] at hj)
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hm (y) (hy : y ∈ .disc w ::ₘ x ::ₘ r) : y ∈ l :=
    Multiset.mem_coe.1 (hl ▸ Multiset.mem_add.2 (.inr hy))
  obtain ⟨v, hv⟩ := exists_letters hα h.toIsNodal (hm (.disc w) (by simp))
  obtain rfl : letters v = w := hv
  have hxl := hm x (by simp)
  have hpq : p ≠ q := by
    have := Multiset.coe_nodup.2 ((List.nodup_flatten.1 h.toIsNodal.nodup_ends).1 _
      (List.mem_map_of_mem hxl))
    simpa [hj.coe_ends] using this
  rcases h.stable _ (hm _ (by simp)) hlen p q (by
    rcases hj with rfl | rfl
    exacts [.inl hxl, .inr hxl]) hq with
    hp | ⟨h1, c, a, t, hc, rfl⟩
  · obtain - | ⟨a, - | ⟨a', - | ⟨_, _⟩⟩⟩ := v
    · simp at hp
    · simp at hp hq
      exact absurd (hp.trans hq.symm) hpq
    · refine ⟨[.disc (letters [a, a']), x], r, by
        simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, zero_add], by simp,
        _, .exceptional (b := a.2) (b' := a'.2) ?_, rfl, by simp⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [absurd rfl hpq, hj, hj.symm, absurd rfl hpq]
    · simp at hlen
      omega
  · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 ((List.length_map _).symm.trans h1)
    obtain ⟨_ | ⟨a, t⟩, hu⟩ := exists_letters hα h.toIsNodal hc
    · simp [CellItem.word] at hu
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    obtain rfl : q = d.1 := by simpa using hq
    have hlab : l.labelAfter a.1 = l.labelBefore d.1 ∧ l.labelAfter d.1 = l.labelBefore a.1 := by
      rcases hj with rfl | rfl
      exacts [h.toIsNodal.edge_labels _ _ hxl, (h.toIsNodal.edge_labels _ _ hxl).symm]
    have hd := hm (.disc (letters [d])) (by simp)
    have hla : l.labelBefore a.1 = _ :=
      labelBefore_word h.toIsNodal hc (w := a :: t) rfl d.2 (j := 0) (by simp)
    have hld : l.labelBefore d.1 = _ :=
      labelBefore_word h.toIsNodal hd (w := [d]) rfl d.2 (j := 0) (by simp)
    rw [Nat.cast_zero, zero_sub, cyclicLetter_neg_one (by simp)] at hla hld
    rw [CellList.labelAfter_eq h.nodup_slots hc (v := some a.2) List.mem_cons_self, hld,
      CellList.labelAfter_eq h.nodup_slots hd (v := some d.2) List.mem_cons_self, hla] at hlab
    have hc' : CellItem.annulus c (letters (a :: t)) ∈ r := by
      have hc' := Multiset.mem_coe.2 hc
      rw [hl, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_cons] at hc'
      obtain hc' | hc' | rfl | hc' := hc'
      · obtain ⟨g, hg, hcg⟩ := List.mem_flatten.1 (Multiset.mem_coe.1 hc')
        obtain ⟨C, hg', hC, hC'⟩ := hG g hg
        have hn : ((l : Items α β).bind fun y => (y.ends : Multiset ℕ)).Nodup := by
          simpa using h.toIsNodal.ends_perm.nodup_iff.2 h.nodup_slots
        rw [hl, Multiset.add_bind, Multiset.nodup_add] at hn
        cases hg' with
        | @freeAnnulus _ _ _ _ _ y _ hy =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hcg
          obtain hcg | rfl := hcg
          · injection hcg with _ hcg
            obtain rfl := congrArg Prod.fst (List.cons.inj hcg).1
            refine (Multiset.disjoint_left.1 hn.2.2 (Multiset.mem_bind.2 ⟨y,
              List.mem_flatten.2 ⟨_, hg, by simp⟩, (?_ : a.1 ∈ (y.ends : Multiset ℕ))⟩)
              (Multiset.mem_bind.2 ⟨x, by simp, ?_⟩)).elim
            · simp [hy.coe_ends]
            · simp [hj.coe_ends]
          · simp [Joins] at hy
        | exceptional hy =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hcg
          subst hcg
          simp [Joins] at hy
        | freeDisc => exact absurd rfl hC'
        | _ => cases hC
      · cases hc'
      · simp [Joins] at hj
      · exact hc'
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hc'
    refine ⟨[.annulus c (letters (a :: t)), x, .disc (letters [d])], r, ?_, by simp,
      ⟨t, false, d.2, d.2, some (some c)⟩, ?_, rfl, by simp⟩
    · simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, zero_add]
      rw [Multiset.cons_swap x, Multiset.cons_swap (CellItem.disc _), Multiset.cons_swap x]
    · obtain ⟨a, b⟩ := a
      obtain rfl : b = d.2 := Option.some.inj hlab.1
      refine .freeAnnulus (fun r hr => ?_) hj
      obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hr
      simpa using hlab.2.symm

theorem sum_getElem {X Y : Type*} (w : List X) (f : X → Y) :
    ∑ j : Fin w.length, ({f w[(j : ℕ)]} : Multiset Y) = w.map f := by
  rw [sum_singleton, Fin.univ_val_map]
  exact congrArg _ ((List.map_ofFn ..).symm.trans (congrArg _ List.ofFn_getElem))

theorem coe_flatten {X : Type*} (G : List (List X)) :
    (G.flatten : Multiset X) = ∑ k : Fin G.length, (G[(k : ℕ)] : Multiset X) := by
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem G fun g => (g : Multiset X)).symm
  induction G with
  | nil => rfl
  | cons g G ih => simp [← ih]

theorem exists_perm_ofFn {n : ℕ} {I : List (Fin n × ℕ)}
    (h : (I.map Prod.fst).Perm (List.finRange n)) :
    ∃ s : Fin n → ℕ, I.Perm (List.ofFn fun o => (o, s o)) := by
  have hn : (I.map Prod.fst).Nodup := h.nodup_iff.2 (List.nodup_finRange n)
  choose s hs using fun o => List.mem_map.1 (h.mem_iff.2 (List.mem_finRange o))
  refine ⟨fun o => (s o).2, ?_⟩
  rw [List.ofFn_eq_map]
  refine List.Perm.trans ?_ (h.map _)
  rw [List.map_map, List.map_congr_left (g := id) fun p hp => ?_, List.map_id]
  have := List.inj_on_of_nodup_map hn (hs p.1).1 hp (hs p.1).2
  simp [this]

/-- The marked open boundaries of a list are put to its end. -/
theorem perm_append (l : CellList α β) : l.Perm
    (l.filter (fun x => x.openInIndex.isNone ∧ x.openOutIndex.isNone) ++
      ((l.filterMap CellItem.openInIndex).map (fun p => .openIn p.1 p.2) ++
      (l.filterMap CellItem.openOutIndex).map fun p => .openOut p.1 p.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | openIn o a => exact (ih.cons _).trans List.perm_middle.symm
    | openOut o a =>
      rw [← List.append_assoc] at ih ⊢
      exact (ih.cons _).trans List.perm_middle.symm
    | _ => exact ih.cons _

/-- **Every list can be sorted** by discs and annuli. -/
theorem exists_sorting (hα : α.numClosed = 0) (h : l.IsSurface) : Nonempty (Sorting l) := by
  obtain ⟨G, r, hl, hG, hr⟩ := exists_exceptional hα h l.length [] l (by simp) (by simp) (by simp)
  obtain ⟨r, rfl⟩ := Quot.exists_rep r
  have hp : l.Perm (G.flatten ++ r) := Multiset.coe_eq_coe.1 hl
  -- the marked boundaries
  have hG' (x) (hx : x ∈ G.flatten) : x.openInIndex = none ∧ x.openOutIndex = none := by
    obtain ⟨g, hg, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨C, hC, -⟩ := hG g hg
    cases hC with
    | freeAnnulus hw hy =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain rfl | rfl := hy <;> obtain rfl | rfl | rfl := hx <;> exact ⟨rfl, rfl⟩
    | exceptional hy =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain rfl | rfl := hy <;> obtain rfl | rfl := hx <;> exact ⟨rfl, rfl⟩
    | _ =>
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨rfl, rfl⟩
  obtain ⟨s, hs⟩ := exists_perm_ofFn (I := r.filterMap CellItem.openInIndex) (by
    have := ((hp.filterMap _).map _).symm.trans h.toIsNodal.openIn_perm
    rwa [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun x hx => (hG' x hx).1] at this)
  obtain ⟨t, ht⟩ := exists_perm_ofFn (I := r.filterMap CellItem.openOutIndex) (by
    have := ((hp.filterMap _).map _).symm.trans h.toIsNodal.openOut_perm
    rwa [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun x hx => (hG' x hx).2] at this)
  -- the edges
  let r₀ := r.filter fun x => x.openInIndex.isNone ∧ x.openOutIndex.isNone
  obtain ⟨E, hE⟩ : r₀.filter (fun x => ¬x.ends = []) ∈
      range (List.map fun e : ℕ × ℕ => CellItem.edge e.1 e.2) := by
    rw [range_list_map]
    intro x hx
    simp only [r₀, List.mem_filter, decide_eq_true_eq, Option.isNone_iff_eq_none] at hx
    cases x with
    | edge a b => exact ⟨(a, b), rfl⟩
    | closedIn c => exact (Fin.cast hα c).elim0
    | openIn => simp [CellItem.openInIndex] at hx
    | openOut => simp [CellItem.openOutIndex] at hx
    | _ => simp [CellItem.ends] at hx
  -- the other discs and annuli
  have hG'' (g) (hg : g ∈ G ++ (r₀.filter fun x => x.ends = []).map ([·])) :
      ∃ C : Shape β, C.ListedBy g ∧ (C.annulus = none → ∀ e ∈ E,
        e.1 ∈ C.word.map Prod.fst ∨ e.2 ∈ C.word.map Prod.fst → 3 ≤ C.word.length) := by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨C, hC, -, h⟩ := hG g hg
      exact ⟨C, hC, fun h' => absurd h' h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    obtain ⟨hx, he⟩ := List.mem_filter.1 hx
    have hx := (List.mem_filter.1 hx).1
    have hxl := hp.mem_iff.2 (List.mem_append_right _ hx)
    have hE {e} (he : e ∈ E) : .edge e.1 e.2 ∈ r :=
      (List.mem_filter.1 (List.mem_filter.1 (hE ▸ List.mem_map_of_mem he)).1).1
    obtain ⟨v, hv⟩ := exists_letters hα h.toIsNodal hxl
    cases x with
    | freeDisc b => exact ⟨_, .freeDisc b, fun _ e _ he => by simp at he⟩
    | disc w =>
      obtain rfl : letters v = w := hv
      obtain _ | ⟨p, v⟩ := v
      · exact absurd rfl (h.toIsNodal.disc_ne_nil _ hxl)
      refine ⟨_, .disc p v, fun _ e he h => ?_⟩
      rw [← List.length_map (as := p :: v)]
      rcases h with h | h
      · exact hr _ hx _ (hE he) e.2 e.1 (.inr rfl) (by simpa using h)
      · exact hr _ hx _ (hE he) e.1 e.2 (.inl rfl) (by simpa using h)
    | annulus c w =>
      obtain rfl : letters v = w := hv
      obtain _ | ⟨p, v⟩ := v
      · exact absurd rfl (h.toIsNodal.annulus_ne_nil _ _ hxl)
      exact ⟨_, .annulus c p v, fun h => by simp at h⟩
    | _ => simp [CellItem.ends] at he
  choose C hC hC' using fun k : Fin (G ++ (r₀.filter fun x => x.ends = []).map ([·])).length =>
    hG'' _ (List.getElem_mem k.2)
  refine ⟨⟨_, E.length, C, fun k => _, fun k => E[(k : ℕ)], s, t, hC, fun k hk i =>
    hC' k hk _ (List.getElem_mem i.2), ?_⟩⟩
  have hs := hs.map fun p => (CellItem.openIn p.1 p.2 : CellItem L (Fin β.numClosed)
    (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
  have ht := ht.map fun p => (CellItem.openOut p.1 p.2 : CellItem L (Fin β.numClosed)
    (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
  rw [List.map_ofFn] at hs ht
  rw [← coe_flatten, sum_getElem E fun e => CellItem.edge e.1 e.2, hE, sum_singleton, sum_singleton,
    Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_add, Multiset.coe_add, Multiset.coe_add,
    Multiset.coe_eq_coe, List.flatten_append, ← List.flatMap_def, List.flatMap_singleton']
  simp only [List.append_assoc]
  refine hp.trans (.append_left _ ((perm_append r).trans ?_))
  rw [← List.append_assoc (r₀.filter _)]
  refine .append ?_ (hs.append ht)
  simp only [decide_not]
  exact (List.filter_append_perm (fun x => decide (x.ends = [])) r₀).symm

end Existence

end FurtherNotions.SurfaceStrata
