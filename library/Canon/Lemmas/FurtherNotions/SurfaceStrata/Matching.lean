/-
The components of two surfaces with the same list.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Final
import Canon.Lemmas.ChainFactorization.Cellular.PairSurface
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reading

/-!
# Components of surfaces with the same list

If a list presents two surfaces, their components correspond and have the same items.  An edge
belongs to a component, and is not a node, if it ends at a disc with less than three slots, because
the surfaces are stable.

## Main results

* `FurtherNotions.SurfaceStrata.Reading.exists_equiv_hole`: the components.
* `FurtherNotions.SurfaceStrata.Reading.exists_equiv_nodes`: the nodes.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Function Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {S T : BorderedNodalSurface α β}
  {l : CellList α β}

section Joins

variable {x y p : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
  {g : CellList α β} {a b c d : ℕ}

theorem Joins.left_mem (h : Joins x a b) : a ∈ x.ends := by
  obtain rfl | rfl := h <;> simp [CellItem.ends]

theorem Joins.right_mem (h : Joins x a b) : b ∈ x.ends := by
  obtain rfl | rfl := h <;> simp [CellItem.ends]

theorem Joins.eq_or_eq (h : Joins x a b) (h' : Joins x c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  obtain rfl | rfl := h <;> simp only [Joins, CellItem.edge.injEq] at h' <;> omega

/-- An item without ends is not an edge. -/
theorem Joins.eq_or_mem (h : Joins y a b) (hx : x.ends = []) (hx' : x ∈ p :: y :: g) :
    x = p ∨ x ∈ g := by
  obtain rfl | hx' := List.mem_cons.1 hx'
  · exact .inl rfl
  · refine .inr ((List.mem_cons.1 hx').resolve_left ?_)
    rintro rfl
    exact List.not_mem_nil (hx ▸ h.left_mem)

end Joins

namespace Reading

variable (R : Reading S l) (R' : Reading T l) {i : Fin S.holes} {j : Fin T.holes}
  {x y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)} {a b : ℕ}

theorem mem_of_mem_items (hi : i ∈ R.hole) (hx : x ∈ R.items i) : x ∈ l :=
  R.mem_iff.2 (.inl ⟨i, hi, hx⟩)

include R in
theorem eq_of_mem_ends (hx : x ∈ l) (hy : y ∈ l) (ha : a ∈ x.ends) (ha' : a ∈ y.ends) : x = y :=
  ChainFactorization.eq_of_mem_ends (by
    rw [← List.flatMap_def]
    exact R.ends_perm.nodup_iff.2 R.nodup) hx hy ha ha'

/-- A special point is not an end of an edge that belongs to a component. -/
theorem slot_notMem_ends (hi : i ∈ R.hole) (hx : x ∈ R.items i) (s : Special S) :
    R.slot s ∉ x.ends := fun hs => by
  have h := R.coe_slots ▸ Multiset.coe_nodup.2 R.nodup
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h).2.2
    (Multiset.mem_sum.2 ⟨i, hi, List.mem_flatMap.2 ⟨x, hx, hs⟩⟩)
    (Multiset.mem_sum.2 ⟨s, Finset.mem_univ s, Multiset.mem_singleton_self _⟩)

/-- An edge of a list is a node or belongs to a component. -/
theorem mem_edge (hx : x ∈ l) (h : Joins x a b) :
    (∃ i ∈ R.hole, x ∈ R.items i) ∨ ∃ k, R.edge k = x := by
  obtain h1 | h1 | ⟨o, rfl⟩ | ⟨o, rfl⟩ := R.mem_iff.1 hx
  · exact .inl h1
  · exact .inr h1
  · simp [Joins] at h
  · simp [Joins] at h

/-- An edge at a disc with less than three slots belongs to the component of the disc. -/
theorem mem_items_of_disc (hi : i ∈ R.hole) {w} (hw : .disc w ∈ R.items i) (hw3 : w.length < 3)
    (hb : b ∈ w.map Prod.fst) (hx : x ∈ l) (h : Joins x a b) : x ∈ R.items i := by
  have hbx := h.right_mem
  have own {y} (hy : y ∈ R.items i) (hby : b ∈ y.ends) : x ∈ R.items i :=
    R.eq_of_mem_ends hx (R.mem_of_mem_items hi hy) hbx hby ▸ hy
  have hd := R.describes i hi
  generalize hg : R.items i = g at hd
  cases hd with
  | freeDisc => simp [hg] at hw
  | @disc _ ζ t v h1 h2 =>
    simp only [hg, List.mem_singleton, CellItem.disc.injEq] at hw
    subst hw
    obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i', hi', hx'⟩ | ⟨k, rfl⟩ := R.mem_edge hx h
    · exact (R.slot_notMem_ends hi' hx' s hbx).elim
    have hk : s ∈ range (Sum.inr ∘ Sum.inr) := by
      rw [← Multiset.mem_coe, (R.joins k).coe_ends, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hbx
      obtain h3 | h3 := hbx
      exacts [⟨_, (R.injective_slot h3).symm⟩, ⟨_, (R.injective_slot h3).symm⟩]
    have h3 := S.stable i h1.1 h1.2 ⟨s, hk, (h2.2 s).1 hs⟩
    classical
    rw [Nat.subtype_card (t :: v).toFinset fun s => by rw [List.mem_toFinset, h2.2],
      List.toFinset_card_of_nodup h2.nodup] at h3
    simp only [List.length_map] at hw3
    exact (hw3.not_ge h3).elim
  | annulus => simp [hg] at hw
  | freeAnnulus _ _ _ h1 =>
    obtain h2 | h2 := h1.eq_or_mem rfl (hg ▸ hw)
    · cases h2
    obtain rfl := CellItem.disc.inj (List.mem_singleton.1 h2)
    obtain rfl := List.mem_singleton.1 hb
    exact hg ▸ own (hg ▸ List.mem_cons_of_mem _ List.mem_cons_self) h1.right_mem
  | exceptional _ _ _ h1 =>
    obtain h2 | h2 := h1.eq_or_mem rfl (hg ▸ hw)
    · obtain rfl := CellItem.disc.inj h2
      refine hg ▸ own (hg ▸ List.mem_cons_of_mem _ List.mem_cons_self) ?_
      obtain rfl | rfl := List.mem_pair.1 hb
      exacts [h1.left_mem, h1.right_mem]
    · cases h2

/-- An item without ends belongs to a component. -/
theorem exists_mem_items (hx : x ∈ l) (h : x.ends = []) : ∃ i ∈ R.hole, x ∈ R.items i := by
  obtain h1 | ⟨k, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩ := R.mem_iff.1 hx
  · exact h1
  · obtain h1 | h1 := R.joins k <;> simp [h1, CellItem.ends] at h
  · simp [CellItem.ends] at h
  · simp [CellItem.ends] at h

/-- A special point of one surface is not an end of an edge that belongs to a component of another
surface with the same list. -/
theorem slot_notMem_ends_items (hj : j ∈ R'.hole) (hx : x ∈ R'.items j) (s : Special S) :
    R.slot s ∉ x.ends := fun hs => by
  obtain ⟨w, a, b, hw, hw3, hb, h⟩ : ∃ w a b, .disc w ∈ R'.items j ∧ w.length < 3 ∧
      b ∈ w.map Prod.fst ∧ Joins x a b := by
    have hd := R'.describes j hj
    generalize R'.items j = g at hd hx
    cases hd with
    | freeDisc | disc | annulus => simp_all [CellItem.ends]
    | @freeAnnulus _ _ _ _ a b _ _ _ _ h =>
      refine ⟨_, a, b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Nat.one_lt_succ_succ 1, List.mem_cons_self, ?_⟩
      obtain rfl | hx := List.mem_cons.1 hx
      · cases hs
      obtain rfl | hx := List.mem_cons.1 hx
      · exact h
      · cases List.mem_singleton.1 hx ▸ hs
    | @exceptional _ _ a b _ _ _ _ h =>
      refine ⟨_, a, b, List.mem_cons_self, lt_add_one 2,
        List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      obtain rfl | hx := List.mem_cons.1 hx
      · cases hs
      · exact List.mem_singleton.1 hx ▸ h
  obtain ⟨i, hi, hw'⟩ := R.exists_mem_items (R'.mem_of_mem_items hj hw) rfl
  exact R.slot_notMem_ends hi (R.mem_items_of_disc hi hw' hw3 hb (R'.mem_of_mem_items hj hx) h) s hs

/-- The first item of a component determines the others. -/
theorem items_eq (hi : i ∈ R.hole) (hj : j ∈ R'.hole) (hx : (R.items i).head? = some x)
    (hx' : x ∈ R'.items j) : R.items i = R'.items j := by
  have no {y a b s} (hy : y ∈ R'.items j) (h : Joins y a b) (hs : R.slot s = a ∨ R.slot s = b) :
      False := R.slot_notMem_ends_items R' hj hy s <| by
    obtain hs | hs := hs
    exacts [hs ▸ h.left_mem, hs ▸ h.right_mem]
  have no' {y a b s} (hy : y ∈ R.items i) (h : Joins y a b) (hs : a = R'.slot s) : False :=
    R'.slot_notMem_ends_items R hi hy s (hs ▸ h.left_mem)
  have edge {y z a b b'} (hy : y ∈ R.items i) (hz : z ∈ R'.items j) (h : Joins y a b)
      (h' : Joins z a b') : y = z :=
    R.eq_of_mem_ends (R.mem_of_mem_items hi hy) (R'.mem_of_mem_items hj hz) h.left_mem h'.left_mem
  have head {p q : ℕ × Option L} {v w} (h : p :: v = q :: w) : p.1 = q.1 :=
    congrArg Prod.fst (List.head_eq_of_cons_eq h)
  have h1 := R.describes i hi
  have h2 := R'.describes j hj
  generalize R.items i = g at *
  generalize R'.items j = g' at *
  have snd {p q : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
      {r} : q ∈ p :: q :: r := List.mem_cons_of_mem _ List.mem_cons_self
  cases h1 with
  | freeDisc =>
    obtain rfl := Option.some.inj hx
    cases h2 with
    | freeDisc => simpa using hx'
    | disc | annulus => simp at hx'
    | freeAnnulus _ _ _ h2 => simpa using h2.eq_or_mem rfl hx'
    | exceptional _ _ _ h2 => simpa using h2.eq_or_mem rfl hx'
  | disc =>
    obtain rfl := Option.some.inj hx
    cases h2 with
    | disc => simpa using hx'
    | freeDisc | annulus => simp at hx'
    | freeAnnulus _ _ _ h2 =>
      obtain h | h := h2.eq_or_mem rfl hx'
      · cases h
      · exact (no snd h2 (.inr (head (CellItem.disc.inj (List.mem_singleton.1 h))))).elim
    | exceptional _ _ _ h2 =>
      obtain h | h := h2.eq_or_mem rfl hx'
      · exact (no snd h2 (.inl (head (CellItem.disc.inj h)))).elim
      · cases h
  | annulus =>
    obtain rfl := Option.some.inj hx
    cases h2 with
    | annulus => simpa using hx'
    | freeDisc | disc => simp at hx'
    | freeAnnulus _ _ _ h2 =>
      obtain h | h := h2.eq_or_mem rfl hx'
      · exact (no snd h2 (.inl (head (CellItem.annulus.inj h).2))).elim
      · simp at h
    | exceptional _ _ _ h2 => simpa using h2.eq_or_mem rfl hx'
  | freeAnnulus _ _ _ h1 =>
    obtain rfl := Option.some.inj hx
    cases h2 with
    | annulus => exact (no' snd h1 (head (CellItem.annulus.inj (List.mem_singleton.1 hx')).2)).elim
    | freeDisc | disc => simp at hx'
    | freeAnnulus _ _ _ h2 =>
      obtain h | h := h2.eq_or_mem rfl hx'
      · simp only [CellItem.annulus.injEq, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, ⟨rfl, h3⟩, h4⟩ := h
        obtain rfl := edge snd snd h1 h2
        rw [(h1.eq_or_eq h2).elim And.right fun h => h.2.trans h.1, h3, h4]
      · simp at h
    | exceptional _ _ _ h2 => simpa using h2.eq_or_mem rfl hx'
  | exceptional _ _ _ h1 =>
    obtain rfl := Option.some.inj hx
    cases h2 with
    | disc => exact (no' snd h1 (head (CellItem.disc.inj (List.mem_singleton.1 hx')))).elim
    | freeDisc | annulus => simp at hx'
    | freeAnnulus _ _ _ h2 => simpa using h2.eq_or_mem rfl hx'
    | exceptional _ _ _ h2 =>
      obtain h | h := h2.eq_or_mem rfl hx'
      · simp only [CellItem.disc.injEq, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, h3⟩, ⟨rfl, h4⟩, -⟩ := h
        rw [edge snd snd h1 h2, h3, h4]
      · cases h

theorem exists_head (hi : i ∈ R.hole) : ∃ x g, R.items i = x :: g ∧ x.ends = [] ∧ x ∉ g := by
  have h := R.describes i hi
  generalize R.items i = g at h
  cases h with
  | freeDisc | disc | annulus => exact ⟨_, _, rfl, rfl, List.not_mem_nil⟩
  | freeAnnulus _ _ _ h =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    obtain rfl | rfl := h <;> simp
  | exceptional _ _ _ h =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    obtain rfl | rfl := h <;> simp

open Classical in
/-- The number of components with the same items. -/
theorem card_filter_items (hi : i ∈ R.hole) (hx : (R.items i).head? = some x) :
    {k ∈ R.hole | R.items k = R.items i}.card = l.count x := by
  obtain ⟨y, g, hg, h0, h1⟩ := R.exists_head hi
  obtain rfl : y = x := by rwa [hg, List.head?_cons, Option.some.injEq] at hx
  have h2 : ∀ k ∈ R.hole, (R.items k).count y = if R.items k = R.items i then 1 else 0 := by
    intro k hk
    split_ifs with h
    · rw [h, hg, List.count_cons_self, List.count_eq_zero.2 h1]
    · exact List.count_eq_zero.2 fun h' => h (R.items_eq R hi hk hx h').symm
  have h3 (k) : y ≠ R.edge k := fun h => List.not_mem_nil (h0 ▸ h ▸ (R.joins k).left_mem)
  have h4 (o) : y ≠ .openIn o (R.slot (.inl o)) := fun h => by simp [h, CellItem.ends] at h0
  have h5 (o) : y ≠ .openOut o (R.slot (.inr (.inl o))) := fun h => by
    simp [h, CellItem.ends] at h0
  have := congrArg (Multiset.count y) R.eq_sum
  simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_singleton, h3, h4, h5,
    if_false, Finset.sum_const_zero, add_zero, Multiset.coe_count] at this
  rw [this, Finset.card_filter, Finset.sum_congr rfl h2]

open Classical in
theorem card_filter_le (g : CellList α β) :
    {i ∈ R.hole | R.items i = g}.card ≤ {j ∈ R'.hole | R'.items j = g}.card := by
  obtain h | ⟨i, hi⟩ := {i ∈ R.hole | R.items i = g}.eq_empty_or_nonempty
  · simp [h]
  · obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
    clear hi
    obtain ⟨x, g, hg, h0, -⟩ := R.exists_head hi'
    have hx : (R.items i).head? = some x := by rw [hg, List.head?_cons]
    obtain ⟨j, hj, hxj⟩ := R'.exists_mem_items
      (R.mem_of_mem_items hi' (List.mem_of_head? hx)) h0
    have h := R.items_eq R' hi' hj hx hxj
    rw [R.card_filter_items hi' hx, h, R'.card_filter_items hj (h ▸ hx)]

/-- **Two surfaces with the same list** have the same components. -/
theorem exists_equiv_hole : ∃ κ : R.hole ≃ R'.hole, ∀ i, R'.items (κ i) = R.items i := by
  classical
  have h {S : BorderedNodalSurface α β} (R : Reading S l) (g : CellList α β) :
      Nat.card {i : R.hole // R.items i = g} = {i ∈ R.hole | R.items i = g}.card :=
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ R.hole) (R.items · = g))).trans
      (Nat.subtype_card _ fun i => Finset.mem_filter)
  have e (g : CellList α β) : Nonempty ({i : R.hole // R.items i = g} ≃
      {j : R'.hole // R'.items j = g}) :=
    Finite.card_eq.1 ((h R g).trans
      (((R.card_filter_le R' g).antisymm (R'.card_filter_le R g)).trans (h R' g).symm))
  exact ⟨.ofFiberEquiv fun g => (e g).some, Equiv.ofFiberEquiv_map fun g => (e g).some⟩

theorem edge_mem (k : Fin S.nodes) : R.edge k ∈ l :=
  R.mem_iff.2 (.inr (.inl ⟨k, rfl⟩))

theorem injective_edge : Injective R.edge := fun k k' h => by
  obtain ⟨h, -⟩ | ⟨h, -⟩ := (R.joins k).eq_or_eq (h ▸ R.joins k')
  all_goals simpa using R.injective_slot h

/-- The nodes of two surfaces with the same list. -/
theorem exists_equiv_nodes : ∃ τ : Fin S.nodes ≃ Fin T.nodes, ∀ k, R'.edge (τ k) = R.edge k := by
  have h {S T : BorderedNodalSurface α β} (R : Reading S l) (R' : Reading T l) :
      range R.edge ⊆ range R'.edge := by
    rintro _ ⟨k, rfl⟩
    exact (R'.mem_edge (R.edge_mem k) (R.joins k)).resolve_left fun ⟨j, hj, h⟩ =>
      R.slot_notMem_ends_items R' hj h _ (R.joins k).left_mem
  exact exists_equiv_of_range_eq (g := id) R.injective_edge R'.injective_edge injective_id
    (by rw [image_id, (h R R').antisymm (h R' R)])

theorem slot_openIn (o : Fin α.numOpen) : R'.slot (.inl o) = R.slot (.inl o) :=
  R'.eq_slot_openIn (R.mem_iff.2 (.inr (.inr (.inl ⟨o, rfl⟩))))

theorem slot_openOut (o : Fin β.numOpen) : R'.slot (.inr (.inl o)) = R.slot (.inr (.inl o)) :=
  R'.eq_slot_openOut (R.mem_iff.2 (.inr (.inr (.inr ⟨o, rfl⟩))))

end Reading

end FurtherNotions.SurfaceStrata
