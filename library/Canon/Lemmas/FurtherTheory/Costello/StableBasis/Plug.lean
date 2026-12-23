/-
Putting slots in place of a slot of a disc or annulus.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Koszul

/-!
# Putting slots in place of a slot

If the edge between a slot `y` and a disc with at most one further slot is contracted, then that
slot, or nothing, takes the place of `y`.  This is `plug y t`, with `t` the list of further slots of
the disc.  Substitutions at different slots commute (`plug_comm`).

## Main definitions

* `FurtherTheory.Costello.plug`: the slots `t` in place of the slot `y` of an item.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}

/-- Put the slots `t` in place of the slot `y` of a word. -/
def substWord (y : ℕ) (t : List ℕ) (w : List (ℕ × Option L)) : List (ℕ × Option L) :=
  w.flatMap fun q => if q.1 = y then t.map (·, q.2) else [q]

/-- Put the slots `t` in place of the slot `y` of an item; a disc that loses its only slot is a
disc without marked points. -/
def plug (y : ℕ) (t : List ℕ) : Item α β → Item α β
  | freeDisc v => freeDisc v
  | disc w => match w, substWord y t w with
    | [(_, some v)], [] => freeDisc v
    | _, w' => disc w'
  | annulus c w => annulus c (substWord y t w)
  | edge a b => edge a b
  | closedIn c a => closedIn c a
  | openIn o a => openIn o a
  | openOut o a => openOut o a

variable {y : ℕ} {t : List ℕ}

/-- The first letter of a word. -/
theorem substWord_cons (q : ℕ × Option L) (w : List (ℕ × Option L)) :
    substWord y t (q :: w) = (if q.1 = y then t.map (·, q.2) else [q]) ++ substWord y t w := by
  simp [substWord]

/-- Words are substituted letter by letter. -/
theorem substWord_append (v w : List (ℕ × Option L)) :
    substWord y t (v ++ w) = substWord y t v ++ substWord y t w := by
  simp [substWord]

/-- At most one slot in place of one makes no word longer. -/
theorem length_substWord_le (ht : t.length ≤ 1) (w : List (ℕ × Option L)) :
    (substWord y t w).length ≤ w.length := by
  induction w with
  | nil => simp [substWord]
  | cons q w ih =>
    rw [substWord_cons, length_append, length_cons]
    split_ifs
    · rw [length_map]; omega
    · rw [length_singleton]; omega

/-- Forgetting a slot of a word makes it shorter. -/
theorem length_substWord_nil_lt {w : List (ℕ × Option L)} (h : y ∈ w.map Prod.fst) :
    (substWord y [] w).length < w.length := by
  obtain ⟨q, hq, rfl⟩ := mem_map.1 h
  obtain ⟨v, v', rfl⟩ := append_of_mem hq
  have h₁ := length_substWord_le (y := q.1) (t := []) (by simp) v
  have h₂ := length_substWord_le (y := q.1) (t := []) (by simp) v'
  rw [substWord_append, substWord_cons]
  simp
  omega

/-- A word without the slot does not change. -/
theorem substWord_eq_self {w : List (ℕ × Option L)} (h : y ∉ w.map Prod.fst) :
    substWord y t w = w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    simp only [map_cons, mem_cons, not_or] at h
    rw [substWord_cons, ih h.2, if_neg (Ne.symm h.1), singleton_append]

/-- A word without repetitions loses at most one slot. -/
theorem length_le_substWord {w : List (ℕ × Option L)} (hw : (w.map Prod.fst).Nodup) :
    w.length ≤ (substWord y t w).length + 1 := by
  induction w with
  | nil => simp
  | cons q w ih =>
    rw [map_cons, nodup_cons] at hw
    rw [substWord_cons]
    by_cases h : q.1 = y
    · rw [substWord_eq_self (h ▸ hw.1)]
      simp
    · have := ih hw.2
      rw [if_neg h]
      simp
      omega

/-- Substitutions at different slots of a word commute. -/
theorem substWord_comm {y y' : ℕ} {t t' : List ℕ} (hyy : y ≠ y') (hy : y ∉ t') (hy' : y' ∉ t)
    (w : List (ℕ × Option L)) :
    substWord y' t' (substWord y t w) = substWord y t (substWord y' t' w) := by
  have key : ∀ {z : ℕ} {u u' : List ℕ} {l : Option L}, z ∉ u →
      substWord z u' (u.map (·, l)) = u.map (·, l) := fun h => substWord_eq_self (by simpa using h)
  induction w with
  | nil => rfl
  | cons q w ih =>
    simp only [substWord_cons, substWord_append, ih]
    congr 1
    by_cases h : q.1 = y
    · have h' : q.1 ≠ y' := fun e => hyy (h.symm.trans e)
      rw [if_pos h, if_neg h', key hy']
      simp [substWord, h]
    · by_cases h' : q.1 = y'
      · rw [if_neg h, if_pos h', key hy]
        simp [substWord, h']
      · rw [if_neg h, if_neg h']
        simp [substWord, h, h']

/-- A disc with other than one slot stays a disc with slots. -/
theorem plug_disc {w : List (ℕ × Option L)} (hw : w.length ≠ 1) :
    plug y t (disc w : Item α β) = disc (substWord y t w) := by
  match w with
  | [] => rfl
  | [q] => simp at hw
  | q :: r :: w => simp [plug]

/-- No component gains a dimension. -/
theorem degree_plug_le (ht : t.length ≤ 1) (x : Item α β) :
    (plug y t x).degree d ≤ x.degree d := by
  cases x with
  | disc w =>
    by_cases hw : w.length = 1
    · obtain ⟨⟨c, lc⟩, rfl⟩ := length_eq_one_iff.1 hw
      have := length_substWord_le (y := y) ht [(c, lc)]
      simp only [plug]
      split
      · simp [degree, cellDim, detCount]
      · simp [degree, cellDim, detCount] at this ⊢
        omega
    · rw [plug_disc hw]
      have := length_substWord_le (y := y) ht w
      simp [degree, cellDim, detCount]
      omega
  | annulus c w =>
    have := length_substWord_le (y := y) ht w
    simp [plug, degree, cellDim, detCount]
    omega
  | _ => exact le_rfl

/-- Putting one slot in place of another keeps the degrees. -/
theorem degree_plug_single (b : ℕ) (x : Item α β) : (plug y [b] x).degree d = x.degree d := by
  have hl (w : List (ℕ × Option L)) : (substWord y [b] w).length = w.length := by
    induction w with
    | nil => rfl
    | cons q w ih =>
      rw [substWord_cons, length_append, ih, length_cons]
      split_ifs <;> simp [add_comm]
  cases x with
  | disc w =>
    by_cases hw : w.length = 1
    · obtain ⟨⟨c, lc⟩, rfl⟩ := length_eq_one_iff.1 hw
      by_cases hc : c = y <;> simp [plug, substWord, hc, degree, cellDim, detCount]
    · simp [plug_disc hw, degree, cellDim, detCount, hl]
  | annulus c w => simp [plug, degree, cellDim, detCount, hl]
  | _ => rfl

/-- A slot of an item is a slot of the list. -/
theorem mem_slots {l : CellList α β} {x : Item α β} (hx : x ∈ l) {a : ℕ}
    (ha : a ∈ x.word.map Prod.fst) : a ∈ l.slots := by
  rw [CellList.slots, map_flatMap]
  exact mem_flatMap.2 ⟨x, hx, ha⟩

/-- Items without the slot `y` do not change. -/
theorem plug_eq_self {x : Item α β} (h : y ∉ x.word.map Prod.fst) : plug y t x = x := by
  cases x with
  | disc w =>
    by_cases hw : w.length = 1
    · obtain ⟨⟨c, lc⟩, rfl⟩ := length_eq_one_iff.1 hw
      have hc : c ≠ y := fun e => h (by simp [word, e])
      simp [plug, substWord, hc]
    · rw [plug_disc hw, substWord_eq_self (by simpa [word] using h)]
  | annulus c w => rw [plug, substWord_eq_self (by simpa [word] using h)]
  | _ => rfl

/-- A list without the slot does not change. -/
theorem map_plug_eq_self {R : CellList α β} (h : y ∉ R.slots) : R.map (plug y t) = R :=
  (map_congr_left fun _ hx => plug_eq_self fun hy => h (mem_slots hx hy)).trans (map_id R)

/-- No new slots but those put in. -/
theorem notMem_word_plug {z : ℕ} {x : Item α β} (hz : z ∉ t) (hx : z ∉ x.word.map Prod.fst) :
    z ∉ (plug y t x).word.map Prod.fst := by
  have key (w : List (ℕ × Option L)) (hw : z ∉ w.map Prod.fst) :
      z ∉ (substWord y t w).map Prod.fst := by
    induction w with
    | nil => simp [substWord]
    | cons q w ih =>
      rw [map_cons, mem_cons, not_or] at hw
      rw [substWord_cons, map_append, mem_append, not_or]
      refine ⟨?_, ih hw.2⟩
      split_ifs
      · simpa using hz
      · simpa using hw.1
  cases x with
  | disc w =>
    have := key w hx
    simp only [plug]
    split
    · simp [word]
    · exact this
  | annulus c w => exact key w hx
  | _ => exact hx

/-- **Substitutions at different slots commute.** -/
theorem plug_comm {y y' : ℕ} {t t' : List ℕ} (ht : t.length ≤ 1) (ht' : t'.length ≤ 1)
    (hyy : y ≠ y') (hy : y ∉ t') (hy' : y' ∉ t) {x : Item α β} (hn : (x.word.map Prod.fst).Nodup)
    (hl : t = [] → t' = [] → ∀ q r, x = disc [q, r] → (q.1 = y ∧ r.1 = y' ∨ q.1 = y' ∧ r.1 = y) →
      q.2 = r.2) :
    plug y' t' (plug y t x) = plug y t (plug y' t' x) := by
  by_cases h : y ∈ x.word.map Prod.fst
  swap
  · rw [plug_eq_self h, plug_eq_self (notMem_word_plug hy h)]
  by_cases h' : y' ∈ x.word.map Prod.fst
  swap
  · rw [plug_eq_self h', plug_eq_self (notMem_word_plug hy' h')]
  cases x with
  | disc w =>
    change y ∈ w.map Prod.fst at h
    change y' ∈ w.map Prod.fst at h'
    change (w.map Prod.fst).Nodup at hn
    have h₁ := length_le_substWord (y := y) (t := t) hn
    have h₂ := length_le_substWord (y := y') (t := t') hn
    match w with
    | [] => simp at h
    | [q] => simp_all
    | [(q, lq), (r, lr)] =>
      have hqr : q = y ∧ r = y' ∨ q = y' ∧ r = y := by
        simp only [map_cons, map_nil, mem_cons, not_mem_nil, or_false] at h h'
        omega
      replace hl := fun e e' => hl e e' _ _ rfl hqr
      match t, t', ht, ht' with
      | [], [], _, _ =>
        obtain rfl : lq = lr := hl rfl rfl
        rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases lq <;>
          simp [plug, substWord, hyy, hyy.symm]
      | [b], [], _, _ =>
        have hb : b ≠ y' := fun e => hy' (by simp [e])
        rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [plug, substWord, hyy, hyy.symm, hb]
      | [], [b], _, _ =>
        have hb : b ≠ y := fun e => hy (by simp [e])
        rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [plug, substWord, hyy, hyy.symm, hb]
      | [b], [c], _, _ =>
        have hb : b ≠ y' := fun e => hy' (by simp [e])
        have hc : c ≠ y := fun e => hy (by simp [e])
        rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [plug, substWord, hyy, hyy.symm, hb, hc]
    | q :: r :: s :: w =>
      simp only [length_cons] at h₁ h₂
      rw [plug_disc (w := q :: r :: s :: w) (by simp), plug_disc (w := q :: r :: s :: w) (by simp),
        plug_disc (by omega), plug_disc (by omega), substWord_comm hyy hy hy']
  | annulus c w => simp only [plug, substWord_comm hyy hy hy']
  | _ => rfl

/-- Renaming as putting one slot in place of another. -/
theorem mapSlots_mapEnds_eq {b : ℕ} {f g : ℕ → ℕ} {x : Item α β}
    (hw : ∀ q ∈ x.word, f q.1 = if q.1 = y then b else q.1) (he : ∀ e ∈ x.ends, f (g e) = e) :
    mapSlots f (mapEnds g x) = plug y [b] x := by
  have key : ∀ w : List (ℕ × Option L), (∀ q ∈ w, f q.1 = if q.1 = y then b else q.1) →
      w.map (Prod.map f id) = substWord y [b] w := fun w => by
    induction w with
    | nil => simp [substWord]
    | cons q w ih =>
      intro h
      rw [map_cons, ih fun r hr => h r (mem_cons_of_mem _ hr), substWord_cons]
      have := h q mem_cons_self
      split_ifs at this ⊢ <;> simp [Prod.map, this]
  cases x with
  | disc w =>
    rw [mapEnds, mapSlots, key w hw]
    · by_cases h : w.length = 1
      · obtain ⟨⟨c, lc⟩, rfl⟩ := length_eq_one_iff.1 h
        by_cases hc : c = y <;> simp [plug, substWord, hc]
      · rw [plug_disc h]
    all_goals simp
  | annulus c w => rw [mapEnds, mapSlots, key w hw, plug] <;> simp
  | freeDisc => rfl
  | edge => simp_all [mapEnds, mapSlots, plug, ends]
  | closedIn => simp_all [mapEnds, mapSlots, plug, ends]
  | openIn => simp_all [mapEnds, mapSlots, plug, ends]
  | openOut => simp_all [mapEnds, mapSlots, plug, ends]

/-- Putting an unused slot in place of another is a renaming. -/
theorem map_plug_single {b : ℕ} {R : CellList α β} (hs : b ∉ R.slots) (hy : y ∉ R.flatMap ends)
    (hb : b ∉ R.flatMap ends) : R.map (plug y [b]) = R.map (mapSlots (Equiv.swap y b)) := by
  refine map_congr_left fun x hx => ?_
  have hid : mapEnds id x = x := by cases x <;> rfl
  rw [← mapSlots_mapEnds_eq (f := Equiv.swap y b) (g := id), hid]
  · intro q hq
    have hq' : q.1 ≠ b := fun e => hs (e ▸ mem_map_of_mem (mem_flatMap.2 ⟨x, hx, hq⟩))
    by_cases h : q.1 = y
    · simp [h]
    · rw [if_neg h, Equiv.swap_apply_of_ne_of_ne h hq']
  · exact fun e he => Equiv.swap_apply_of_ne_of_ne
      (fun e' => hy (e' ▸ mem_flatMap.2 ⟨x, hx, he⟩)) fun e' => hb (e' ▸ mem_flatMap.2 ⟨x, hx, he⟩)

/-- Substitutions are compatible with renaming. -/
theorem plug_mapSlots (σ : Equiv.Perm ℕ) (x : Item α β) :
    plug (σ y) (t.map σ) (mapSlots σ x) = mapSlots σ (plug y t x) := by
  have key (w : List (ℕ × Option L)) : substWord (σ y) (t.map σ) (w.map (Prod.map σ id)) =
      (substWord y t w).map (Prod.map σ id) := by
    induction w with
    | nil => rfl
    | cons q w ih =>
      rw [map_cons, substWord_cons, substWord_cons, ih, map_append]
      congr 1
      by_cases hq : q.1 = y <;> simp [hq, Function.comp_def]
  cases x with
  | disc w =>
    simp only [mapSlots, plug, key]
    match w, substWord y t w with
    | [(_, some v)], [] => rfl
    | [(_, some v)], q :: u => rfl
    | [(_, none)], u => simp
    | [], u => simp
    | _ :: _ :: _, u => simp
  | annulus c w => simp only [mapSlots, plug, key]
  | _ => rfl

end FurtherTheory.Costello
