/-
All loose places of a surface have the same contraction.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.LoosePlace

/-!
# Confluence of contractions

Two loose places of a surface either lie at the two sides of one disc or one edge, and then their
contractions differ by a renaming, or are apart from each other, and then their contractions
commute.  So the value after contracting a loose place does not depend on the place.

## Main results

* `FurtherTheory.Costello.contract_eq_contract`: all loose places give one value.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}
variable {y y' a b : ℕ} {la lb : Option L} {v : List (ℕ × Option L)} {f : CellList α β → Q}
  {R : CellList α β}

/-- A disc with at most two slots has degree `d`. -/
theorem degree_small {q : ℕ × Option L} (hv : v.length ≤ 1) :
    (disc (q :: v) : Item α β).degree d = d := by
  simp [degree, cellDim, detCount, show v.length + 1 - 3 = 0 by omega]

/-- A disc with at most two slots and an edge have opposite degrees. -/
theorem pair_small {q : ℕ × Option L} (hv : v.length ≤ 1) :
    (disc (q :: v) : Item α β).degree d + (edge y a : Item α β).degree d = 0 := by
  rw [degree_small hv]
  simp [degree, cellDim, detCount]

/-- A disc with at most two slots keeps its degree. -/
theorem degree_plug_small {q : ℕ × Option L} {t : List ℕ} (hv : v.length ≤ 1)
    (ht : t.length ≤ 1) : (plug y t (disc (q :: v)) : Item α β).degree d = d := by
  have hl := length_substWord_le (y := y) ht (q :: v)
  simp only [length_cons] at hl
  rcases eq_or_ne v [] with rfl | hv'
  · simp only [length_nil] at hl
    simp only [plug]
    split
    · simp [degree, cellDim, detCount]
    · simp [degree, cellDim, detCount, show (substWord y t [q]).length - 3 = 0 by omega]
  · have := length_pos_iff.2 hv'
    rw [plug_disc (by simp; omega)]
    simp [degree, cellDim, detCount, show (substWord y t (q :: v)).length - 3 = 0 by omega]

/-- Only one small disc changes. -/
theorem plugged_cons {q : ℕ × Option L} (hv : v.length ≤ 1) {t : List ℕ}
    (hd : (plug y t (disc (q :: v)) : Item α β).degree d = d) (hR : y ∉ R.slots) :
    plugged d y t f (disc (q :: v) :: R) = f (plug y t (disc (q :: v)) :: R) := by
  rw [plugged, if_pos ?_, map_cons, map_plug_eq_self hR]
  intro x hx
  rcases mem_cons.1 hx with rfl | hx
  · rw [hd, degree_small hv]
  · rw [plug_eq_self fun hy => hR (mem_slots hx hy)]

/-- Exchanging two numbers that are no slots changes nothing. -/
theorem map_swap_eq_self {z : ℕ} (ha : a ∉ R.slots) (hz : z ∉ R.slots) (ha' : a ∉ R.flatMap ends)
    (hz' : z ∉ R.flatMap ends) : R.map (mapSlots (Equiv.swap a z)) = R := by
  rw [← map_plug_single hz ha' hz', map_plug_eq_self ha]

/-- The branes before the slots of a disc with two slots. -/
theorem labelBefore_two {l : CellList α β} (h : l.IsNodal)
    (hD : disc [(a, la), (b, lb)] ∈ l) : l.labelBefore a = lb ∧ l.labelBefore b = la := by
  have h₁ : l.next b = a := by
    rw [CellList.next_apply_of_mem_word h.nodup_slots hD (by simp [word])]
    simp [word]
  have h₂ : l.next a = b := by
    rw [CellList.next_apply_of_mem_word h.nodup_slots hD (by simp [word])]
    simp [word]
  constructor
  · rw [← h₁, CellList.labelBefore_next]
    exact CellList.labelAfter_eq h.nodup_slots hD (by simp [word])
  · rw [← h₂, CellList.labelBefore_next]
    exact CellList.labelAfter_eq h.nodup_slots hD (by simp [word])

/-- The brane before the slot of a disc with one slot. -/
theorem labelBefore_one {l : CellList α β} (h : l.IsNodal) (hD : disc [(a, la)] ∈ l) :
    l.labelBefore a = la := by
  have h₁ : l.next a = a := by
    rw [CellList.next_apply_of_mem_word h.nodup_slots hD (by simp [word])]
    simp [word]
  rw [← h₁, CellList.labelBefore_next]
  exact CellList.labelAfter_eq h.nodup_slots hD (by simp [word])

/-- The branes on the two sides of an edge between two small discs. -/
theorem edge_labels_small {l : CellList α β} (h : l.IsNodal) {ly lz : Option L} {z : ℕ}
    (hE : edge y a ∈ l) (hD : disc ((a, la) :: v) ∈ l) (hv : v.length ≤ 1)
    (hD' : disc [(z, lz), (y, ly)] ∈ l) : lz = la ∧ v = (v.map Prod.fst).map (·, ly) := by
  obtain ⟨h₁, h₂⟩ := h.edge_labels y a hE
  rw [CellList.labelAfter_eq h.nodup_slots hD' (v := ly) (by simp [word])] at h₁
  rw [CellList.labelAfter_eq h.nodup_slots hD (v := la) (by simp [word]),
    (labelBefore_two h hD').2] at h₂
  refine ⟨h₂.symm, ?_⟩
  match v, hv with
  | [], _ => rfl
  | [(b, lb)], _ => simp [h₁, (labelBefore_two h hD).1]

/-- Two units at a disc with two slots lie between equal branes. -/
theorem label_unit {l : CellList α β} (h : l.IsNodal) (hD : disc [(a, la)] ∈ l)
    (hE : edge y a ∈ l) {q r : ℕ × Option L} (hx : disc [q, r] ∈ l) (hy : q.1 = y ∨ r.1 = y) :
    q.2 = r.2 := by
  rcases hy with rfl | rfl
  · have := h.unit_labels (v := []) (w := [r]) hD hE hx rfl (by simp)
    simp at this
    rw [this.1, this.2]
  · have := h.unit_labels (v := [q]) (w := []) hD hE hx rfl (by simp)
    simp at this
    rw [this.1, this.2]

/-- A strip between two edges may be absorbed by either. -/
theorem contract_strip (hf : IsKoszul d (R.length + 1) f)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), l.length = R.length + 1 →
      f (l.map (mapSlots σ)) = f l)
    (h : CellList.IsNodal (disc [(a, la), (b, lb)] :: edge y a :: edge y' b :: R))
    (hy : y ≠ b) :
    contract d a [b] y f (disc [(a, la), (b, lb)] :: edge y a :: edge y' b :: R) =
      contract d b [a] y' f (disc [(a, la), (b, lb)] :: edge y a :: edge y' b :: R) := by
  obtain ⟨h₁, h₂, -⟩ := front_data h
  have hs : CellList.slots (edge y' b :: R) = R.slots := rfl
  simp only [map_cons, map_nil, hs, flatMap_cons, ends, cons_append, nil_append, nodup_cons,
    mem_cons, not_or] at h₁ h₂
  have hsign : ((edge y a : Item α β).degree d * (edge y' b : Item α β).degree d).negOnePow =
      d.negOnePow := by
    rw [Int.negOnePow_eq_iff]
    simpa [degree, cellDim, detCount, mul_sub] using Int.even_mul_pred_self d
  have e₁ : (edge y' b :: R).map (plug y [b]) =
      (edge y' y :: R).map (mapSlots (Equiv.swap y b)) := by
    rw [map_cons, map_cons, map_plug_single (by tauto) (by tauto) (by tauto)]
    simp [plug, mapSlots, Equiv.swap_apply_of_ne_of_ne (a := y) (b := b) (x := y') (by tauto)
      (by tauto)]
  have e₂ : (edge y a :: R).map (plug y' [a]) =
      (edge y y' :: R).map (mapSlots (Equiv.swap y' a)) := by
    rw [map_cons, map_cons, map_plug_single (by tauto) (by tauto) (by tauto)]
    simp [plug, mapSlots, Equiv.swap_apply_of_ne_of_ne (a := y') (b := a) (x := y) (by tauto)
      (by tauto)]
  have hF := (hf.contract (a := b) (y := y') (t := [a]) (by simp) (by tauto)).exchange
    [disc [(a, la), (b, lb)]] R (edge y a) (edge y' b) (by simp; omega)
  simp only [singleton_append] at hF
  rw [hF, contract_eq (by simp) ?_ ?_, contract_eq (by simpa using Perm.swap _ _ _) ?_ ?_,
    plugged_single, plugged_single, e₁, e₂, hr _ _ (by simp), hr _ _ (by simp), hsign]
  · exact hf.reverse [] R y' y (by simp)
  · change b ∉ CellList.slots R
    tauto
  · simp only [flatMap_cons, ends, cons_append, nil_append, mem_cons]
    tauto
  · change a ∉ CellList.slots R
    tauto
  · simp only [flatMap_cons, ends, cons_append, nil_append, mem_cons]
    tauto

/-- A strip between two edges may be absorbed by either, the first being absorbed by a further
disc. -/
theorem contract_strip_end {z : ℕ} {lz ly : Option L} (hf : IsKoszul d (R.length + 2) f)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), l.length = R.length + 2 →
      f (l.map (mapSlots σ)) = f l)
    (h : CellList.IsNodal
      (disc ((a, la) :: v) :: edge y a :: disc [(z, lz), (y, ly)] :: edge y' z :: R))
    (hv : v.length ≤ 1) :
    contract d a (v.map Prod.fst) y f
        (disc ((a, la) :: v) :: edge y a :: disc [(z, lz), (y, ly)] :: edge y' z :: R) =
      contract d z [y] y' f
        (disc ((a, la) :: v) :: edge y a :: disc [(z, lz), (y, ly)] :: edge y' z :: R) := by
  obtain ⟨h₁, h₂, -⟩ := front_data h
  have hs : CellList.slots (disc [(z, lz), (y, ly)] :: edge y' z :: R) = z :: y :: R.slots := rfl
  simp only [hs, flatMap_cons, ends, cons_append, nil_append, nodup_cons, mem_cons, mem_append,
    not_or, nodup_append] at h₁ h₂
  have hG := hf.contract (a := z) (y := y') (t := [y]) (by simp) (by tauto)
  have hG' := hG.cons (n := R.length + 3) (disc [(z, lz), (y, ly)])
  obtain ⟨hl₁, hl₂⟩ := edge_labels_small h (a := a) (y := y) (la := la) (by simp) (by simp) hv
    (lz := lz) (ly := ly) (z := z) (by simp)
  rw [contract_eq (by simp) ?_ ?_, IsKoszul.pair (R := edge y' z :: R) hG _ (pair_small hv),
    IsKoszul.pair hG' _ (pair_small hv), contract_eq (by simp) ?_ ?_, plugged_single]
  · have hp : plug (α := α) (β := β) y (v.map Prod.fst) (disc [(z, lz), (y, ly)]) =
        disc ((z, lz) :: (v.map Prod.fst).map (·, ly)) := by
      rw [plug_disc (by simp)]
      simp [substWord, h₁.2.2.1.1.1]
    have hR := map_plug_eq_self (t := v.map Prod.fst) h₁.2.2.1.2.1
    have hyD : y ∉ CellList.slots (disc ((a, la) :: v) :: R) := by
      have h₃ : y ∉ v.map Prod.fst := fun hy => h₁.2.2.2 y hy y (by simp) rfl
      have h₄ := h₁.2.2.1.2.1
      simp only [CellList.slots] at h₄
      simp only [CellList.slots, flatMap_cons, word, map_append, map_cons, cons_append,
        mem_cons, mem_append]
      tauto
    have e₁ : (disc ((a, la) :: v) :: edge y a :: R).map (plug y' [y]) =
        (disc ((a, la) :: v) :: edge y' a :: R).map (mapSlots (Equiv.swap y' y)) := by
      have := map_plug_single (R := disc ((a, la) :: v) :: R) (y := y') (b := y)
        hyD (by simpa [ends] using h₂.2.2.1.2)
        (by simpa [ends] using h₂.1.2.2.2)
      rw [map_cons, map_cons, cons.injEq] at this
      rw [map_cons, map_cons, map_cons, map_cons, this.1, this.2]
      simp [plug, mapSlots, Equiv.swap_apply_of_ne_of_ne (a := y') (b := y) (x := a)
        (by tauto) (by tauto)]
    have e₂ : disc ((z, la) :: v) :: edge y' z :: R =
        (disc ((a, la) :: v) :: edge y' a :: R).map (mapSlots (Equiv.swap a z)) := by
      rw [map_cons, map_cons, map_swap_eq_self (by tauto) (by tauto) (by tauto) (by tauto)]
      have hv' : v.map (Prod.map (Equiv.swap a z) id) = v := by
        refine (map_congr_left fun q hq => ?_).trans (map_id v)
        have hz := h₁.2.2.2 q.1 (mem_map_of_mem hq) z (by simp)
        have ha : q.1 ≠ a := fun e => h₁.1.1 (e ▸ mem_map_of_mem hq)
        exact Prod.ext (Equiv.swap_apply_of_ne_of_ne ha hz) rfl
      simp [mapSlots, hv', Equiv.swap_apply_of_ne_of_ne (a := a) (b := z) (x := y')
        (by tauto) (by tauto)]
    rw [plugged, if_pos ?_, map_cons, map_cons, hR, hp, ← hl₂, hl₁, e₁, hr _ _ (by simp)]
    · change f (disc ((z, la) :: v) :: edge y' z :: R) = _
      rw [e₂, hr _ _ (by simp)]
    · intro x hx
      rcases mem_cons.1 hx with rfl | hx
      · rw [hp, degree_small (by simpa using hv), degree_small (by simp)]
      · rw [plug_eq_self]
        intro hy
        rcases mem_cons.1 hx with rfl | hx
        · simp [word] at hy
        · exact h₁.2.2.1.2.1 (mem_slots hx hy)
  · simp only [CellList.slots, flatMap_cons, word, map_append, map_cons, cons_append,
      mem_cons, mem_append, nil_append] at h₁ ⊢
    have h₃ : z ∉ v.map Prod.fst := fun hy => h₁.2.2.2 z hy z (by simp) rfl
    tauto
  · simp only [flatMap_cons, ends, cons_append, nil_append, mem_cons]
    tauto
  · rw [hs]
    simp only [mem_cons]
    tauto
  · simp only [flatMap_cons, ends, cons_append, nil_append, mem_cons]
    tauto

/-- An edge between two small discs may be contracted into either. -/
theorem contract_shared {ly : Option L} {v' : List (ℕ × Option L)}
    (hf : IsKoszul d (R.length + 1) f)
    (h : CellList.IsNodal (disc ((a, la) :: v) :: edge y a :: disc ((y, ly) :: v') :: R))
    (hv : v.length ≤ 1) (hv' : v'.length ≤ 1) :
    contract d a (v.map Prod.fst) y f
        (disc ((a, la) :: v) :: edge y a :: disc ((y, ly) :: v') :: R) =
      contract d y (v'.map Prod.fst) a f
        (disc ((a, la) :: v) :: edge y a :: disc ((y, ly) :: v') :: R) := by
  obtain ⟨h₁, h₂, -⟩ := front_data h
  have hs : CellList.slots (disc ((y, ly) :: v') :: R) = y :: (v'.map Prod.fst ++ R.slots) := by
    simp [CellList.slots, word]
  simp only [hs, flatMap_cons, ends, nil_append, nodup_cons, mem_cons, mem_append, not_or,
    nodup_append] at h₁ h₂
  have hG := hf.contract (a := y) (y := a) (t := v'.map Prod.fst) (by simpa using hv') (by tauto)
  have hsign : ((disc ((a, la) :: v) : Item α β).degree d *
      (edge y a : Item α β).degree d).negOnePow = d.negOnePow := by
    rw [degree_small hv, Int.negOnePow_eq_iff]
    have := (Int.even_mul_succ_self d).neg
    simpa [degree, cellDim, detCount, mul_add, add_comm, sub_eq_add_neg] using this
  have h₃ := hG.exchange [disc ((y, ly) :: v')] R (disc ((a, la) :: v)) (edge y a) (by simp; omega)
  have h₄ := hG.reverse [disc ((y, ly) :: v')] (disc ((a, la) :: v) :: R) y a (by simp; omega)
  rw [singleton_append, singleton_append] at h₃ h₄
  rw [contract_eq (by simp) ?_ ?_, hG.pair _ (pair_small hv), h₃, h₄, hsign, smul_smul,
    Int.units_mul_self, one_smul, contract_eq (by simp) ?_ ?_, plugged_cons hv' ?_ ?_,
    plugged_cons hv ?_ ?_]
  · obtain ⟨e₁, e₂⟩ := h.edge_labels y a (by simp)
    rw [CellList.labelAfter_eq h.nodup_slots (x := disc ((y, ly) :: v')) (v := ly) (by simp)
      (by simp [word])] at e₁
    rw [CellList.labelAfter_eq h.nodup_slots (x := disc ((a, la) :: v)) (v := la) (by simp)
      (by simp [word])] at e₂
    match v, v', hv, hv' with
    | [], [], _, _ =>
      rw [labelBefore_one h (a := a) (la := la) (by simp)] at e₁
      subst e₁
      cases ly <;> simp [plug, substWord]
    | [(b, lb)], [], _, _ =>
      rw [(labelBefore_two h (a := a) (la := la) (b := b) (lb := lb) (by simp)).1] at e₁
      have hb : b ≠ a := fun e => h₁.1.1 (by simp [e])
      simp [plug, substWord, e₁, hb]
    | [], [(b, lb)], _, _ =>
      rw [(labelBefore_two h (a := y) (la := ly) (b := b) (lb := lb) (by simp)).1] at e₂
      have hb : b ≠ y := fun e => h₁.2.2.1.1.1 (by simp [e])
      simp [plug, substWord, e₂, hb]
    | [(b, lb)], [(c, lc)], _, _ =>
      rw [(labelBefore_two h (a := a) (la := la) (b := b) (lb := lb) (by simp)).1] at e₁
      rw [(labelBefore_two h (a := y) (la := ly) (b := c) (lb := lc) (by simp)).1] at e₂
      have hb : b ≠ a := fun e => h₁.1.1 (by simp [e])
      have hc : c ≠ y := fun e => h₁.2.2.1.1.1 (by simp [e])
      have := hf.rotate [] R (b, lb) [(c, lc)] (by simp)
      simpa [plug, substWord, e₁, e₂, hb, hc] using this
  · exact degree_plug_small hv (by simpa using hv')
  · tauto
  · exact degree_plug_small hv' (by simpa using hv)
  · tauto
  · simp only [CellList.slots, flatMap_cons, word, map_append, map_cons, cons_append, mem_cons,
      mem_append] at h₁ ⊢
    have h₃ : y ∉ v.map Prod.fst := fun hy => h₁.2.2.2 y hy y (by simp) rfl
    tauto
  · simp only [flatMap_cons, ends, nil_append]
    tauto
  · rw [hs, mem_cons, mem_append]
    tauto
  · simp only [flatMap_cons, ends, nil_append]
    tauto

/-- The degree of a list if no component loses a dimension. -/
theorem degree_map_plug {t : List ℕ} (h : ∀ x ∈ R, (plug y t x).degree d = x.degree d) :
    CellList.degree (R.map (plug y t)) d = R.degree d := by
  rw [CellList.degree, map_map, CellList.degree]
  exact congrArg sum (map_congr_left h)

/-- The marked point of an annulus stays off a slot. -/
theorem mark_plug {t : List ℕ} {y' : ℕ} (hy' : y' ∉ t) (ht : t.length ≤ 1)
    (hm : t = [] → ∀ c q u, annulus c (q :: u) ∈ R → q.1 ≠ y)
    (hm' : ∀ c q u, annulus c (q :: u) ∈ R → q.1 ≠ y') :
    ∀ c q u, annulus c (q :: u) ∈ R.map (plug y t) → q.1 ≠ y' := by
  intro c q u hx
  obtain ⟨x, hxR, hx⟩ := mem_map.1 hx
  cases x with
  | annulus c' w =>
    simp only [plug, annulus.injEq] at hx
    obtain ⟨rfl, hw⟩ := hx
    match w with
    | [] => simp [substWord] at hw
    | r :: w =>
      rw [substWord_cons] at hw
      by_cases hr : r.1 = y
      · match t, ht with
        | [], _ => exact absurd hr (hm rfl _ _ _ hxR)
        | [b], _ =>
          simp only [if_pos hr, map_cons, map_nil, singleton_append, cons.injEq] at hw
          rw [← hw.1]
          exact fun e => hy' (by simp [← e])
      · simp only [if_neg hr, singleton_append, cons.injEq] at hw
        rw [← hw.1]
        exact hm' _ _ _ hxR
  | disc w =>
    simp only [plug] at hx
    split at hx <;> simp at hx
  | _ => simp [plug] at hx

open Classical in
/-- Two loose places apart from each other, contracted one after the other. -/
theorem contract_two {a' : ℕ} {la' : Option L} {v' : List (ℕ × Option L)} {m : ℤ}
    {f' : CellList α β → Q}
    (hf : ∀ (l : CellList α β) (a t y), l.length = R.length + 2 → l.IsNodal → l.degree d = m →
      IsLoose l a t y → f l = contract d a t y f' l)
    (h : CellList.IsNodal
      (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R))
    (hm : CellList.degree
      (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R) d = m)
    (hp : IsLoose (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R)
      a (v.map Prod.fst) y)
    (hp' : IsLoose (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R)
      a' (v'.map Prod.fst) y')
    (hy : y ∉ v'.map Prod.fst) (hy' : y' ∉ v.map Prod.fst) :
    contract d a (v.map Prod.fst) y f
        (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R) =
      if ∀ x ∈ R, (plug y' (v'.map Prod.fst) (plug y (v.map Prod.fst) x)).degree d = x.degree d then
        f' (R.map fun x => plug y' (v'.map Prod.fst) (plug y (v.map Prod.fst) x))
      else 0 := by
  have hv : v.length ≤ 1 := by simpa using hp.length_le
  have hv' : v'.length ≤ 1 := by simpa using hp'.length_le
  obtain ⟨h₁, h₂, -⟩ := front_data h
  have hs : CellList.slots (disc ((a', la') :: v') :: edge y' a' :: R) =
      a' :: (v'.map Prod.fst ++ R.slots) := by
    simp [CellList.slots, word]
  simp only [hs, flatMap_cons, ends, cons_append, nil_append, nodup_cons, mem_cons, mem_append,
    not_or, nodup_append] at h₁ h₂
  have hD : plug y (v.map Prod.fst) (disc ((a', la') :: v')) =
      (disc ((a', la') :: v') : Item α β) :=
    plug_eq_self (by simp only [word, map_cons, mem_cons, not_or]; tauto)
  have hE : plug y (v.map Prod.fst) (edge y' a') = (edge y' a' : Item α β) := rfl
  have hR : ∀ x : Item α β, (plug y' (v'.map Prod.fst) (plug y (v.map Prod.fst) x)).degree d =
      x.degree d → (plug y (v.map Prod.fst) x).degree d = x.degree d := fun x e =>
    le_antisymm (degree_plug_le hp.length_le x)
      (e.symm.le.trans (degree_plug_le hp'.length_le _))
  rw [contract_eq (by simp) ?_ ?_, plugged]
  · by_cases c : ∀ x ∈ R, (plug y (v.map Prod.fst) x).degree d = x.degree d
    · have c' : ∀ x ∈ disc ((a', la') :: v') :: edge y' a' :: R,
          (plug y (v.map Prod.fst) x).degree d = x.degree d := by
        simp only [mem_cons, forall_eq_or_imp]
        exact ⟨by rw [hD], rfl, c⟩
      have hS := isNodal_plug h hv hp.notMem c'
      have hd := degree_map_plug c'
      rw [map_cons, map_cons, hD, hE] at hS hd
      rw [if_pos c', map_cons, map_cons, hD, hE]
      rw [hf _ a' (v'.map Prod.fst) y' (by simp) hS ?_ ?_, contract_eq (by simp) ?_ ?_, plugged]
      · rw [map_map]
        refine if_congr ?_ rfl rfl
        rw [forall_mem_map]
        exact forall₂_congr fun x hx => by rw [c x hx]
      · have := (front_data hS).1
        simp only [nodup_cons, mem_append, not_or] at this
        exact this.1.2
      · have := (front_data hS).2.1
        simp only [nodup_cons] at this
        exact this.2.1
      · rw [hd, ← hm]
        simp only [CellList.degree, map_cons, sum_cons, ← add_assoc, pair_small hv, zero_add]
      · refine ⟨hp'.length_le, ⟨_, mem_cons_self, Perm.refl _⟩, by simp, hp'.notMem,
          fun e c q u hx => ?_⟩
        refine mark_plug (R := R) hy' hp.length_le 
          (fun e c q u hx => hp.mark e c q u (by simp [hx]))
          (fun c q u hx => hp'.mark e c q u (by simp [hx])) c q u ?_
        simpa using hx
    · rw [if_neg fun c' => c fun x hx => c' x (by simp [hx]), if_neg fun c' => c fun x hx =>
        hR x (c' x hx)]
  · rw [hs, mem_cons, mem_append]
    tauto
  · simp only [flatMap_cons, ends, cons_append, nil_append, mem_cons]
    tauto

/-- Contractions at two loose places apart from each other commute. -/
theorem contract_disjoint {a' : ℕ} {la' : Option L} {v' : List (ℕ × Option L)} {m : ℤ}
    {f' : CellList α β → Q} (hK : IsKoszul d (R.length + 2) f)
    (hf : ∀ (l : CellList α β) (a t y), l.length = R.length + 2 → l.IsNodal → l.degree d = m →
      IsLoose l a t y → f l = contract d a t y f' l)
    (h : CellList.IsNodal
      (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R))
    (hm : CellList.degree
      (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R) d = m)
    (hp : IsLoose (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R)
      a (v.map Prod.fst) y)
    (hp' : IsLoose (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R)
      a' (v'.map Prod.fst) y')
    (hy : y ∉ v'.map Prod.fst) (hy' : y' ∉ v.map Prod.fst) :
    contract d a (v.map Prod.fst) y f
        (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R) =
      contract d a' (v'.map Prod.fst) y' f
        (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R) := by
  have hv : v.length ≤ 1 := by simpa using hp.length_le
  have p : (disc ((a, la) :: v) :: edge y a :: disc ((a', la') :: v') :: edge y' a' :: R).Perm
      (disc ((a', la') :: v') :: edge y' a' :: disc ((a, la) :: v) :: edge y a :: R) :=
    perm_append_comm_assoc [disc ((a, la) :: v), edge y a] [disc ((a', la') :: v'), edge y' a'] R
  have hA := Alike.perm (Q := Q) (d := d) p
  have h₂ := h.nodup_ends
  simp only [map_cons, flatten_cons, ends, cons_append, nil_append, nodup_cons, mem_cons,
    not_or] at h₂
  have hG := hK.contract (a := a') (y := y') hp'.length_le (by tauto)
  have hG' := hG.cons (n := R.length + 3) (disc ((a', la') :: v'))
  rw [contract_two hf h hm hp hp' hy hy', IsKoszul.pair (R := edge y' a' :: R) hG _ (pair_small hv),
    IsKoszul.pair hG' _ (pair_small hv), contract_two hf (hA.isNodal h) (hA.degree_eq.trans hm)
      (hA.isLoose _ _ _ hp') (hA.isLoose _ _ _ hp) hy' hy]
  have hc : ∀ x ∈ R, plug y' (v'.map Prod.fst) (plug y (v.map Prod.fst) x) =
      plug y (v.map Prod.fst) (plug y' (v'.map Prod.fst) x) := fun x hx => by
    refine plug_comm hp.length_le hp'.length_le (by tauto) hy hy' ?_ fun e e' q r hqr hyq => ?_
    · exact (nodup_flatten.1 (CellList.slots_eq_flatten _ ▸ h.nodup_slots)).1 _
        (mem_map.2 ⟨x, by simp [hx], rfl⟩)
    · obtain rfl := map_eq_nil_iff.1 e
      exact label_unit h (a := a) (la := la) (y := y) (by simp) (by simp) (by simp [← hqr, hx])
        (by tauto)
  refine if_congr (forall₂_congr fun x hx => by rw [hc x hx]) ?_ rfl
  rw [map_congr_left hc]

/-- **Confluence**: all loose places of a surface give one value. -/
theorem contract_eq_contract {l : CellList α β} {a' : ℕ} {t t' : List ℕ} {m : ℤ}
    {f' : CellList α β → Q} (hK : IsKoszul d n f)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), l.length = n → f (l.map (mapSlots σ)) = f l)
    (hf : ∀ (l : CellList α β) (a t y), l.length = n → l.IsNodal → l.degree d = m →
      IsLoose l a t y → f l = contract d a t y f' l)
    (hl : l.length = n + 2) (h : l.IsNodal) (hm : l.degree d = m)
    (hp : IsLoose l a t y) (hp' : IsLoose l a' t' y') :
    contract d a t y f l = contract d a' t' y' f l := by
  have hF := hK.contract hp.length_le (ne_of_edge_mem h hp.edge)
  have hG := hK.contract hp'.length_le (ne_of_edge_mem h hp'.edge)
  -- the first place in front
  obtain ⟨la, v, R, rfl, hE, hA⟩ := exists_front_disc (Q := Q) (d := d) [] hp.length_le hp.disc
  obtain ⟨R, hA'⟩ := exists_front_edge (Q := Q) (d := d) [disc ((a, la) :: v)]
    (hp.edge.imp (hE _ _) (hE _ _))
  replace hA := hA.trans hA'
  simp only [nil_append, singleton_append] at hA
  refine hA.eq _ _ (hl ▸ hF) (hl ▸ hG) ?_
  replace h := hA.isNodal h
  replace hm := hA.degree_eq.trans hm
  replace hp := hA.isLoose _ _ _ hp
  replace hp' := hA.isLoose _ _ _ hp'
  replace hl := hA.length_eq.symm.trans hl
  clear hA hA' hE
  have hv : v.length ≤ 1 := by simpa using hp.length_le
  obtain ⟨h₁, h₂, -⟩ := front_data h
  obtain ⟨w, hw, hwt⟩ := hp'.disc
  simp only [mem_cons, disc.injEq, reduceCtorEq, false_or] at hw
  rcases hw with rfl | hw
  · -- the same disc
    have hwt' : (a :: v.map Prod.fst).Perm (a' :: t') := hwt
    by_cases haa : a' = a
    · subst haa
      have ht : v.map Prod.fst = t' := by
        have := hwt'.cons_inv
        match v, hv with
        | [], _ => exact (nil_perm.1 this).symm
        | [q], _ => exact (singleton_perm.1 this)
      have hy : y = y' := by
        rcases hp'.edge with he | he
        · simpa using h.eq_of_mem_ends (a := a') (x := edge y a') (by simp) he (by simp [ends])
            (by simp [ends])
        · have := h.eq_of_mem_ends (a := a') (x := edge y a') (by simp) he (by simp [ends])
            (by simp [ends])
          simp only [edge.injEq] at this
          exact this.1.trans this.2
      rw [ht, hy]
    · match v, hv with
      | [], _ => simp_all
      | [(b, lb)], _ =>
        obtain rfl : a' = b := by
          have := hwt'.symm.subset mem_cons_self
          simpa [haa] using this
        obtain rfl : t' = [a] := by
          have : [a', a].Perm (a' :: t') := (Perm.swap _ _ _).trans hwt'
          exact (singleton_perm.1 this.cons_inv).symm
        have hya : y ≠ a' := by simpa using hp.notMem
        have he : edge y' a' ∈ R ∨ edge a' y' ∈ R := by
          have := hp'.edge
          simp only [mem_cons, reduceCtorEq, edge.injEq, false_or] at this
          tauto
        obtain ⟨R', hA⟩ := exists_front_edge (Q := Q) (d := d)
          [disc [(a, la), (a', lb)], edge y a] he
        simp only [cons_append, nil_append] at hA
        refine hA.eq _ _ (hl ▸ hF) (hl ▸ hG) ?_
        obtain rfl : n = R'.length + 1 := by simpa using hl.symm.trans hA.length_eq
        exact contract_strip hK hr (hA.isNodal h) hya
  · -- another disc
    have haa : a' ≠ a := by
      rintro rfl
      rw [nodup_cons, mem_append, not_or] at h₁
      exact h₁.1.2 (mem_slots hw (hwt.symm.subset mem_cons_self))
    obtain ⟨la', v', R', rfl, hE, hA⟩ := exists_front_disc (Q := Q) (d := d)
      [disc ((a, la) :: v), edge y a] hp'.length_le ⟨w, hw, hwt⟩
    simp only [cons_append, nil_append] at hA
    have hv' : v'.length ≤ 1 := by simpa using hp'.length_le
    by_cases hee : a' = y ∧ y' = a
    · obtain ⟨rfl, rfl⟩ := hee
      refine hA.eq _ _ (hl ▸ hF) (hl ▸ hG) ?_
      obtain rfl : n = R'.length + 1 := by simpa using hl.symm.trans hA.length_eq
      exact contract_shared hK (hA.isNodal h) hv hv'
    have he : edge y' a' ∈ R' ∨ edge a' y' ∈ R' := by
      have := hp'.edge
      simp only [mem_cons, reduceCtorEq, edge.injEq, false_or] at this
      refine Or.imp (hE _ _) (hE _ _) ?_
      tauto
    obtain ⟨R₀, hA'⟩ := exists_front_edge (Q := Q) (d := d)
      [disc ((a, la) :: v), edge y a, disc ((a', la') :: v')] he
    simp only [cons_append, nil_append] at hA'
    replace hA := hA.trans hA'
    refine hA.eq _ _ (hl ▸ hF) (hl ▸ hG) ?_
    obtain rfl : n = R₀.length + 2 := by simpa using hl.symm.trans hA.length_eq
    by_cases hy : y ∈ v'.map Prod.fst
    · match v', hv' with
      | [(b, lb)], _ =>
        obtain rfl : y = b := by simpa using hy
        exact contract_strip_end hK hr (hA.isNodal h) hv
    by_cases hy' : y' ∈ v.map Prod.fst
    · match v, hv with
      | [(b, lb)], _ =>
        obtain rfl : y' = b := by simpa using hy'
        have hA₂ := Alike.perm (Q := Q) (d := d) (perm_append_comm_assoc
          [disc [(a, la), (y', lb)], edge y a] [disc ((a', la') :: v'), edge y' a'] R₀)
        simp only [cons_append, nil_append] at hA₂
        exact hA₂.eq _ _ (by simpa using hF) (by simpa using hG)
          (contract_strip_end hK hr (hA₂.isNodal (hA.isNodal h)) hv').symm
    exact contract_disjoint hK hf (hA.isNodal h) (hA.degree_eq.trans hm) (hA.isLoose _ _ _ hp)
      (hA.isLoose _ _ _ hp') hy hy'

end FurtherTheory.Costello
