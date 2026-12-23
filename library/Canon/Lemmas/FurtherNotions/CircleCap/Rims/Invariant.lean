/-
Properties of surfaces that depend only on the ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Basic
import Canon.Lemmas.FurtherNotions.CircleCap.Slots

/-!
# Properties of ribbon graphs

A property of surfaces that depends only on the ribbon graph, and does not change when a small disc
is absorbed, does not depend on the representative of a cell.

## Main definitions

* `FurtherNotions.CircleCap.IsContraction`: contracting an edge between two discs.
* `FurtherNotions.CircleCap.IsInvariant`: such properties.

## Main results

* `FurtherNotions.CircleCap.isContraction_merge`: joining two discs across an edge.
* `FurtherNotions.CircleCap.IsInvariant.relation_iff`: related cells have the same properties.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm List

variable {L : Type u} {α β : OpenClosedBoundary L} {l l' R : CellList α β}
  {T : CellList α β → Prop} {a b p q y : ℕ}

/-- `l'` is the surface `l` with the edge between `p` and `q`, on different discs, contracted. -/
structure IsContraction (l l' : CellList α β) (p q : ℕ) : Prop where
  edge_mem : edge p q ∈ l
  sameCycle : (l.next * swap p q).SameCycle p q
  next_eq : l'.next = takeOut p (takeOut q (l.next * swap p q))
  opposite_eq : l'.opposite = swap p q * l.opposite
  openOut_mem_iff : ∀ o s, openOut o s ∈ l' ↔ openOut o s ∈ l
  openIn_mem_iff : ∀ o s, openIn o s ∈ l' ↔ openIn o s ∈ l

/-- The two ends of an edge differ. -/
theorem ne_of_edge_mem (hl : l.IsNodal) (h : edge p q ∈ l) : p ≠ q := fun e => by
  have := hl.nodup_ends
  obtain ⟨A, B, rfl⟩ := append_of_mem h
  simp [ends, e, nodup_append] at this

/-- The next slots do not depend on the order of the items. -/
theorem next_eq_of_perm (hl : l.IsNodal) (h : l.Perm l') : l'.next = l.next := by
  rw [next_eq, next_eq]
  exact prod_formPerm_perm (h.symm.map _) ((h.map _).flatten.nodup_iff.1
    (slots_eq_flatten l ▸ hl.nodup_slots))

/-- The opposite slots do not depend on the order of the items. -/
theorem opposite_eq_of_perm (hl : l.IsNodal) (h : l.Perm l') : l'.opposite = l.opposite := by
  rw [opposite_eq, opposite_eq]
  exact prod_formPerm_perm (h.symm.map _) ((h.map _).flatten.nodup_iff.1 hl.nodup_ends)

/-- Contractions do not depend on the order of the items. -/
theorem IsContraction.of_perm (hl : l.IsNodal) (h : l.Perm l') (h' : IsContraction l' R p q) :
    IsContraction l R p q where
  edge_mem := h.mem_iff.2 h'.edge_mem
  sameCycle := next_eq_of_perm hl h ▸ h'.sameCycle
  next_eq := next_eq_of_perm hl h ▸ h'.next_eq
  opposite_eq := opposite_eq_of_perm hl h ▸ h'.opposite_eq
  openOut_mem_iff o s := (h'.openOut_mem_iff o s).trans h.symm.mem_iff
  openIn_mem_iff o s := (h'.openIn_mem_iff o s).trans h.symm.mem_iff

/-- **Joining two discs across an edge.** -/
theorem isContraction_merge {x y z : CellItem L (Fin β.numClosed) (Fin α.numClosed)
    (Fin α.numOpen) (Fin β.numOpen)} {U V : List ℕ}
    (hl : CellList.IsNodal (x :: y :: edge p q :: R)) (hx : x.word.map Prod.fst ~r U ++ [p])
    (hy : y.word.map Prod.fst ~r V ++ [q]) (hz : z.word.map Prod.fst ~r V ++ U)
    (hx' : x.ends = []) (hy' : y.ends = []) (hz' : z.ends = []) :
    IsContraction (x :: y :: edge p q :: R) (z :: R) p q := by
  have hp : (p :: q :: (V ++ U) ++ R.slots).Perm (CellList.slots (x :: y :: edge p q :: R)) := by
    have h : (p :: q :: (V ++ U)).Perm (x.word.map Prod.fst ++ y.word.map Prod.fst) := by
      refine Perm.trans (perm_iff_count.2 fun a => ?_) (hx.perm.symm.append hy.perm.symm)
      simp only [count_cons, count_append, count_nil]
      omega
    simpa [slots, word, append_assoc] using h.append_right R.slots
  have hn := nodup_append.1 (hp.nodup_iff.2 hl.nodup_slots)
  have hρ (a : ℕ) (ha : a ∈ p :: q :: (V ++ U)) : R.next a = a :=
    next_apply_of_notMem fun h => hn.2.2 a ha a h rfl
  obtain ⟨h₁, h₂⟩ := takeOut_takeOut_formPerm hn.1 hρ
  have hnx : (x.word.map Prod.fst).Nodup ∧ (y.word.map Prod.fst).Nodup := by
    have := hl.nodup_slots
    simp only [slots, flatMap_cons, map_append, nodup_append] at this
    exact ⟨this.1, this.2.1.1⟩
  have e : CellList.next (x :: y :: edge p q :: R) =
      formPerm (U ++ [p]) * formPerm (V ++ [q]) * R.next := by
    rw [← formPerm_eq_of_isRotated hnx.1 hx, ← formPerm_eq_of_isRotated hnx.2 hy]
    simp [CellList.next, nextSlot, word, mul_assoc]
  refine ⟨by simp, e ▸ h₂, ?_, ?_, fun o s => ?_, fun o s => ?_⟩
  · rw [e, h₁, ← formPerm_eq_of_isRotated (hz.nodup_iff.2 hn.1.of_cons.of_cons) hz]
    simp [CellList.next, nextSlot]
  · simp only [CellList.opposite, oppositeEnd, map_cons, prod_cons, flip_eq_formPerm, hx', hy', hz']
    simp [ends]
  · have h {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
        (hx : x.ends = []) : openOut o s ≠ x := fun e => by simp [← e, ends] at hx
    simp [h hx', h hy', h hz']
  · have h {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
        (hx : x.ends = []) : openIn o s ≠ x := fun e => by simp [← e, ends] at hx
    simp [h hx', h hy', h hz']

/-- Taking out the two slots at an edge that ends at a disc `[a, y]`. -/
theorem takeOut_takeOut_bivalent {m : Perm ℕ} {a b y : ℕ} (ha : m a = a) (hy : m y = y)
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y) :
    takeOut b (takeOut a (Equiv.swap a y * m * Equiv.swap b a)) =
      Equiv.swap b y * m * Equiv.swap b y := by
  have h₁ : m b ≠ a := (m.injective.ne_iff' ha).2 hab.symm
  have h₂ : m b ≠ y := (m.injective.ne_iff' hy).2 hby
  have h₃ : takeOut a (Equiv.swap a y * Equiv.swap (m b) a) = Equiv.swap (m b) y := by
    rw [takeOut, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne h₁ h₂, ← mul_assoc,
      Equiv.swap_comm (m b) a, Equiv.swap_comm a y, swap_mul_swap_mul_swap hay.symm h₂.symm]
  rw [mul_assoc, mul_swap_eq_swap_mul, ha, ← mul_assoc, takeOut_mul ha, h₃, takeOut, Perm.mul_apply,
    swap_apply_left, mul_assoc (Equiv.swap b y), mul_swap_eq_swap_mul, hy]

/-- **Absorbing a disc with two slots** is a contraction after renaming. -/
theorem isContraction_bivalent {la lb : Option L}
    (hl : CellList.IsNodal (disc [(a, la), (b, lb)] :: edge y a :: R)) (hy : y ≠ b) :
    IsContraction ((disc [(a, la), (b, lb)] :: edge y a :: R : CellList α β).map
      (mapSlots (Equiv.swap b y))) (R.map (mapEnds fun x => if x = b then y else x)) b a := by
  have hs := hl.nodup_slots
  have he := hl.nodup_ends
  simp only [slots, flatMap_cons, word, map_cons, cons_append, nil_append, nodup_cons, mem_cons,
    not_or] at hs
  simp only [map_cons, ends, flatten_cons, nil_append, cons_append, nodup_cons, mem_cons,
    not_or] at he
  set e := Equiv.swap b y with hedef
  set R' : CellList α β := R.map (mapSlots e) with hR'
  have hn (x : ℕ) : R'.next (e x) = e (R.next x) := by
    rw [next_eq, next_eq, map_map, ← prod_formPerm_map_apply e.injective, map_map]
    simp [Function.comp_def, word_mapSlots, Prod.map]
  have hR (x : ℕ) (hx : x ∉ R.slots) : R.next x = x := next_apply_of_notMem hx
  have hea : e a = a := swap_apply_of_ne_of_ne hs.1.1 (Ne.symm he.1.1)
  have ha : R'.next a = a := by rw [← hea, hn, hR a hs.1.2, hea]
  have hb : R'.next y = y := by rw [← swap_apply_left b y, hn, hR b hs.2.1]
  have h₁ : (disc [(a, la), (b, lb)] :: edge y a :: R : CellList α β).map (mapSlots e) =
      disc [(a, la), (y, lb)] :: edge b a :: R' := by
    simp only [map_cons, mapSlots, Prod.map_apply, id_eq, hea, map_nil]
    rw [swap_apply_left, swap_apply_right]
  have hn₁ : CellList.next (disc [(a, la), (y, lb)] :: edge b a :: R') =
      Equiv.swap a y * R'.next := by
    simp only [CellList.next, nextSlot, map_cons, prod_cons, word]
    simp
  have ho₁ : CellList.opposite (disc [(a, la), (y, lb)] :: edge b a :: R') =
      Equiv.swap b a * R'.opposite := by
    simp [CellList.opposite, oppositeEnd, CellItem.flip]
  have key : ∀ x ∈ R, ∀ t ∈ x.ends, (if t = b then y else t) = e t := fun x hx t ht => by
    have : t ≠ y := fun h => he.1.2 (mem_flatten.2 ⟨_, mem_map_of_mem hx, h ▸ ht⟩)
    split_ifs with h
    · rw [h, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne h this]
  rw [h₁]
  refine ⟨by simp, ?_, ?_, ?_, fun o s => ?_, fun o s => ?_⟩
  · refine SameCycle.trans ⟨1, ?_⟩ ⟨1, ?_⟩ (y := y)
    · rw [zpow_one, hn₁, Perm.mul_apply, swap_apply_left, Perm.mul_apply, ha, swap_apply_left]
    · rw [zpow_one, hn₁, Perm.mul_apply, swap_apply_of_ne_of_ne hy he.1.1, Perm.mul_apply, hb,
        swap_apply_right]
  · rw [hn₁, takeOut_takeOut_bivalent ha hb hs.1.1 (Ne.symm he.1.1) hy.symm]
    ext x
    rw [Perm.mul_apply, Perm.mul_apply, hn, swap_apply_self, next_eq, next_eq]
    simp [word_mapEnds, Function.comp_def]
  · rw [ho₁, ← mul_assoc, swap_mul_self, one_mul, opposite_eq, opposite_eq, hR',
      map_map (g := ends), map_map (g := ends)]
    refine congrArg (fun w => (map formPerm w).prod) (map_congr_left fun x hx => ?_)
    rw [Function.comp_apply, Function.comp_apply, ends_mapEnds, ends_mapSlots]
    exact map_congr_left (key x hx)
  · simp only [mem_cons, reduceCtorEq, false_or, hR', mem_map]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    cases x with
    | openOut o' t => rw [mapEnds, mapSlots, key _ hx t (mem_singleton_self t)]
    | _ => simp [mapEnds, mapSlots]
  · simp only [mem_cons, reduceCtorEq, false_or, hR', mem_map]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    cases x with
    | openIn o' t => rw [mapEnds, mapSlots, key _ hx t (mem_singleton_self t)]
    | _ => simp [mapEnds, mapSlots]

/-- The next slots on a disc with at most two slots. -/
theorem next_next_of_length_le (hl : l.IsNodal) {D : List (ℕ × Option L)} (h : disc D ∈ l)
    (hD : D.length ≤ 2) (hq : q ∈ D.map Prod.fst) : l.next (l.next q) = q := by
  have key {q : ℕ} (hq : q ∈ D.map Prod.fst) : l.next q = formPerm (D.map Prod.fst) q :=
    next_apply_of_mem_word hl.nodup_slots h hq
  rw [key (key hq ▸ formPerm_apply_mem_of_mem hq), key hq]
  match D, hD with
  | [], _ => simp at hq
  | [x], _ => simp
  | [x, y], _ => simp

/-- A property of surfaces that depends only on the ribbon graph with its open boundaries and does
not change when a disc with at most two slots is absorbed. -/
structure IsInvariant (T : CellList α β → Prop) : Prop where
  congr {l l' : CellList α β} (hn : l'.next = l.next) (ho : l'.opposite = l.opposite)
    (hm : ∀ o s, openOut o s ∈ l' ↔ openOut o s ∈ l)
    (hm' : ∀ o s, openIn o s ∈ l' ↔ openIn o s ∈ l) (h : T l) : T l'
  map_slots {l : CellList α β} (hl : l.IsNodal) (f : Perm ℕ) (h : T l) : T (l.map (mapSlots f))
  contract_iff {l l' : CellList α β} {p q : ℕ} (hl : l.IsNodal) (h : IsContraction l l' p q)
    (hq : l.next (l.next q) = q) : T l' ↔ T l

namespace IsInvariant

variable (hT : IsInvariant T)

include hT

/-- The property does not depend on the order of the items. -/
theorem perm_iff (hl : l.IsNodal) (h : l.Perm l') : T l' ↔ T l :=
  have h₁ := next_eq_of_perm hl h
  have h₂ := opposite_eq_of_perm hl h
  ⟨hT.congr h₁.symm h₂.symm (fun _ _ => h.mem_iff) fun _ _ => h.mem_iff,
    hT.congr h₁ h₂ (fun _ _ => h.symm.mem_iff) fun _ _ => h.symm.mem_iff⟩

/-- The property does not depend on the names of the slots. -/
theorem map_slots_iff (hl : l.IsNodal) (f : Perm ℕ) :
    T (l.map (mapSlots f) : CellList α β) ↔ T l := by
  refine ⟨fun h => ?_, hT.map_slots hl f⟩
  have := hT.map_slots (hl.map_slots f) f⁻¹ h
  rwa [map_map, map_congr_left (g := id) fun x _ => ?_, map_id] at this
  cases x <;> simp [mapSlots, Function.comp_def, Prod.map]

/-- **Related cells have the same properties.** -/
theorem relation_iff {d c : ℤ} (hl : l.IsNodal) (h : CellRelation d l c l') (hc : c ≠ 0) :
    T l' ↔ T l := by
  have hl' := h.isNodal hl hc
  have congr {l l' : CellList α β} (hn : l'.next = l.next) (ho : l'.opposite = l.opposite)
      (hm : ∀ o s, openOut o s ∈ l' ↔ openOut o s ∈ l)
      (hm' : ∀ o s, openIn o s ∈ l' ↔ openIn o s ∈ l) : T l' ↔ T l :=
    ⟨hT.congr hn.symm ho.symm (fun o s => (hm o s).symm) fun o s => (hm' o s).symm,
      hT.congr hn ho hm hm'⟩
  cases h with
  | rename => exact hT.map_slots_iff hl _
  | exchange pre post x y => exact hT.perm_iff hl ((Perm.swap _ _ _).append_left _)
  | rotate pre post q t =>
    have hn : (q.1 :: t.map Prod.fst).Nodup := by
      refine Nodup.sublist ?_ hl.nodup_slots
      simp [slots, word]
    have hr : formPerm (t.map Prod.fst ++ [q.1]) = formPerm (q.1 :: t.map Prod.fst) := by
      simpa using formPerm_rotate_one _ hn
    exact congr (by simp [CellList.next, nextSlot, word, hr])
      (by simp [CellList.opposite, oppositeEnd, CellItem.flip]) (by simp) (by simp)
  | reverse pre post a b =>
    exact congr (by simp [CellList.next, nextSlot, word])
      (by simp [CellList.opposite, oppositeEnd, CellItem.flip, Equiv.swap_comm a b]) (by simp)
      (by simp)
  | absorbBivalent pre post a b y la lb hy =>
    have h : (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post).Perm
        (disc [(a, la), (b, lb)] :: edge y a :: (pre ++ post)) :=
      perm_middle.trans ((perm_middle (l₁ := pre)).cons _)
    have h₀ := hl.of_perm h
    have hc := isContraction_bivalent h₀ hy
    have ha : Equiv.swap b y a = a := by
      have hn := h₀.nodup_slots
      simp only [slots, flatMap_cons, word, map_cons, cons_append, nodup_cons, mem_cons,
        not_or] at hn
      exact swap_apply_of_ne_of_ne hn.1.1 (ne_of_edge_mem h₀ (by simp)).symm
    rw [← hT.perm_iff hl h, ← hT.map_slots_iff h₀ (Equiv.swap b y)]
    exact hT.contract_iff (h₀.map_slots _) hc (next_next_of_length_le (h₀.map_slots _)
      (mem_map_of_mem (f := mapSlots _) mem_cons_self) (by simp) (by simp [ha]))
  | absorbUnit pre post a b la lb q r hla hlast =>
    have h : (pre ++ disc [(b, lb)] :: edge a b :: disc [(a, la), q, r] :: post).Perm
        (disc [(a, la), q, r] :: disc [(b, lb)] :: edge a b :: (pre ++ post)) := by
      simpa using (perm_append_comm_assoc pre [disc [(b, lb)], edge a b]
        (disc [(a, la), q, r] :: post)).trans
          (perm_middle (l₁ := [disc [(b, lb)], edge a b] ++ pre))
    have h₀ := hl.of_perm h
    rw [← hT.perm_iff hl h, ← hT.perm_iff hl' perm_middle]
    exact hT.contract_iff h₀ (isContraction_merge (U := [q.1, r.1]) (V := []) h₀
      (isRotated_append (l := [a]) (l' := [q.1, r.1])) (.refl _) (.refl _) rfl rfl rfl)
      (next_next_of_length_le (D := [(b, lb)]) h₀ (by simp) (by simp) (by simp))
  | absorbUnitPair pre post a b v lb hlb =>
    have h : (pre ++ disc [(b, lb)] :: edge a b :: disc [(a, some v)] :: post).Perm
        (disc [(a, some v)] :: disc [(b, lb)] :: edge a b :: (pre ++ post)) := by
      simpa using (perm_append_comm_assoc pre [disc [(b, lb)], edge a b]
        (disc [(a, some v)] :: post)).trans (perm_middle (l₁ := [disc [(b, lb)], edge a b] ++ pre))
    have h₀ := hl.of_perm h
    rw [← hT.perm_iff hl h, ← hT.perm_iff hl' perm_middle]
    exact hT.contract_iff h₀ (isContraction_merge (U := []) (V := []) h₀ (.refl _) (.refl _)
      (.refl _) rfl rfl rfl)
      (next_next_of_length_le (D := [(b, lb)]) h₀ (by simp) (by simp) (by simp))
  | unitAtDisc => exact absurd rfl hc
  | unitAtAnnulus => exact absurd rfl hc

end IsInvariant

end FurtherNotions.CircleCap
