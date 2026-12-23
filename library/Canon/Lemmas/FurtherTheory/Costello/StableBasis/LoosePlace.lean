/-
The places where a surface is not stable.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Contraction

/-!
# Loose places of a surface

A surface is not stable where a disc with at most two slots meets an edge to another component, save
that a unit may sit at the marked point of an annulus.  `IsLoose l a t y` says that the slot `a` of
such a disc, with the further slots `t`, is joined to `y`.  A loose place may be moved to the front
of the list, and contracting its edge gives a surface if no dimension is lost.

## Main definitions

* `FurtherTheory.Costello.IsLoose`: the places where a list is not stable.
* `FurtherTheory.Costello.Alike`: lists that differ by a change of representative.

## Main results

* `FurtherTheory.Costello.isNodal_plug`: contractions give surfaces.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}
variable {y : ℕ} {t : List ℕ}

/-- A place where a surface is not stable: the slot `a` of a disc with at most one more slot, joined
by an edge to a slot `y` of another component, not the marked point of an annulus if the disc has
one slot. -/
structure IsLoose (l : CellList α β) (a : ℕ) (t : List ℕ) (y : ℕ) : Prop where
  length_le : t.length ≤ 1
  disc : ∃ w, disc w ∈ l ∧ (w.map Prod.fst).Perm (a :: t)
  edge : edge y a ∈ l ∨ edge a y ∈ l
  notMem : y ∉ t
  mark : t = [] → ∀ c q v, annulus c (q :: v) ∈ l → q.1 ≠ y

/-- Two lists of equal length that functions with the signs of changes of representative see
alike. -/
structure Alike (Q : Type*) [AddCommGroup Q] (d : ℤ) (l l' : CellList α β) : Prop where
  isNodal : l.IsNodal → l'.IsNodal
  length_eq : l.length = l'.length
  degree_eq : l'.degree d = l.degree d
  isLoose : ∀ a t y, IsLoose l a t y → IsLoose l' a t y
  eq : ∀ F G : CellList α β → Q, IsKoszul d l.length F → IsKoszul d l.length G →
    F l' = G l' → F l = G l

variable {l l' l'' : CellList α β}

theorem Alike.refl (l : CellList α β) : Alike Q d l l :=
  ⟨id, rfl, rfl, fun _ _ _ => id, fun _ _ _ _ => id⟩

theorem Alike.trans (h : Alike Q d l l') (h' : Alike Q d l' l'') : Alike Q d l l'' where
  isNodal := h'.isNodal ∘ h.isNodal
  length_eq := h.length_eq.trans h'.length_eq
  degree_eq := h'.degree_eq.trans h.degree_eq
  isLoose a t y := h'.isLoose a t y ∘ h.isLoose a t y
  eq F G hF hG e := h.eq F G hF hG (h'.eq F G (h.length_eq ▸ hF) (h.length_eq ▸ hG) e)

/-- The order of the items. -/
theorem Alike.perm (p : l.Perm l') : Alike Q d l l' where
  isNodal h := h.of_perm p
  length_eq := p.length_eq
  degree_eq := (p.map _).sum_eq.symm
  isLoose a t y h := by
    obtain ⟨h₁, ⟨w, hw, hw'⟩, h₂, h₃, h₄⟩ := h
    exact ⟨h₁, ⟨w, p.mem_iff.1 hw, hw'⟩, h₂.imp p.mem_iff.1 p.mem_iff.1, h₃,
      fun e c q v hv => h₄ e c q v (p.mem_iff.2 hv)⟩
  eq := by
    induction p with
    | nil => exact fun F G _ _ => id
    | cons x _ ih => exact fun F G hF hG e => ih _ _ (hF.cons x) (hG.cons x) e
    | swap x y l =>
      intro F G hF hG e
      have hF' := hF.exchange [] l y x (by simp)
      have hG' := hG.exchange [] l y x (by simp)
      simp only [nil_append] at hF' hG'
      rw [hF', hG', e]
    | trans p _ ih ih' =>
      exact fun F G hF hG e => ih F G hF hG (ih' F G (p.length_eq ▸ hF) (p.length_eq ▸ hG) e)

/-- The first slot of a disc. -/
theorem Alike.rotate (pre post : CellList α β) (q : ℕ × Option L) (v : List (ℕ × Option L)) :
    Alike Q d (pre ++ disc (q :: v) :: post) (pre ++ disc (v ++ [q]) :: post) where
  isNodal h := h.rotate
  length_eq := by simp
  degree_eq := by simp [CellList.degree, degree, cellDim, detCount]
  isLoose a t y h := by
    obtain ⟨h₁, ⟨w, hw, hw'⟩, h₂, h₃, h₄⟩ := h
    refine ⟨h₁, ?_, by simpa using h₂, h₃, by simpa using h₄⟩
    simp only [mem_append, mem_cons, disc.injEq] at hw
    rcases hw with hw | rfl | hw
    · exact ⟨w, by simp [hw], hw'⟩
    · exact ⟨_, by simp, ((perm_append_singleton q v).map _).trans hw'⟩
    · exact ⟨w, by simp [hw], hw'⟩
  eq F G hF hG e := by
    rw [hF.rotate pre post q v (by simp; omega), hG.rotate pre post q v (by simp; omega), e]

/-- The direction of an edge. -/
theorem Alike.reverse (pre post : CellList α β) (a b : ℕ) :
    Alike Q d (pre ++ edge a b :: post) (pre ++ edge b a :: post) where
  isNodal h := h.reverse
  length_eq := by simp
  degree_eq := by simp [CellList.degree, degree, cellDim, detCount]
  isLoose u t y h := by
    obtain ⟨h₁, ⟨w, hw, hw'⟩, h₂, h₃, h₄⟩ := h
    refine ⟨h₁, ⟨w, by simpa using hw, hw'⟩, ?_, h₃, by simpa using h₄⟩
    simp only [mem_append, mem_cons, edge.injEq] at h₂ ⊢
    tauto
  eq F G hF hG e := by
    rw [hF.reverse pre post a b (by simp; omega), hG.reverse pre post a b (by simp; omega), e]

/-- Any rotation of a disc. -/
theorem Alike.rotate_append (pre post : CellList α β) (v v' : List (ℕ × Option L)) :
    Alike Q d (pre ++ disc (v ++ v') :: post) (pre ++ disc (v' ++ v) :: post) := by
  induction v generalizing v' with
  | nil => simpa using Alike.refl (Q := Q) (d := d) (pre ++ disc v' :: post)
  | cons q v ih =>
    have := (Alike.rotate (Q := Q) (d := d) pre post q (v ++ v')).trans
      (by simpa using ih (v' ++ [q]))
    simpa using this

/-- A word with the slots `a` and at most one more begins or ends with `a`. -/
theorem exists_eq_cons {a : ℕ} {w : List (ℕ × Option L)} (hw : (w.map Prod.fst).Perm (a :: t))
    (ht : t.length ≤ 1) :
    ∃ la v, v.map Prod.fst = t ∧ (w = (a, la) :: v ∨ w = v ++ [(a, la)]) := by
  have hl := hw.length_eq
  simp at hl
  match w, t with
  | [], _ => simp at hl
  | [(b, lb)], [] =>
    obtain rfl : b = a := by simpa using hw
    exact ⟨lb, [], by simp⟩
  | [(b, lb)], _ :: _ => simp at hl
  | [(b, lb), (c, lc)], [] => simp at hl
  | [(b, lb), (c, lc)], [e] =>
    simp only [map_cons, map_nil] at hw
    have hb : b = a ∨ b = e := by simpa using hw.subset mem_cons_self
    rcases hb with rfl | rfl
    · obtain rfl : c = e := by simpa using hw.cons_inv
      exact ⟨lb, [(c, lc)], rfl, .inl rfl⟩
    · obtain rfl : c = a := by simpa using (hw.trans (Perm.swap _ _ _)).cons_inv
      exact ⟨lc, [(b, lb)], rfl, .inr rfl⟩
  | [(b, lb), (c, lc)], _ :: _ :: _ => simp at ht
  | _ :: _ :: _ :: _, _ => simp at hl; omega

/-- An edge may be moved to the front. -/
theorem exists_front_edge {a : ℕ} {R : CellList α β} (pre : CellList α β)
    (he : edge y a ∈ R ∨ edge a y ∈ R) :
    ∃ R', Alike Q d (pre ++ R) (pre ++ edge y a :: R') := by
  classical
  rcases he with he | he
  · exact ⟨_, .perm ((perm_cons_erase he).append_left pre)⟩
  · exact ⟨R.erase (edge a y), (Alike.perm ((perm_cons_erase he).append_left pre)).trans
      (.reverse pre _ a y)⟩

/-- A disc with at most two slots may be moved to the front. -/
theorem exists_front_disc {a : ℕ} {R : CellList α β} (pre : CellList α β) (ht : t.length ≤ 1)
    (hd : ∃ w, disc w ∈ R ∧ (w.map Prod.fst).Perm (a :: t)) :
    ∃ la v R', v.map Prod.fst = t ∧ (∀ u z, edge u z ∈ R → edge u z ∈ R') ∧
      Alike Q d (pre ++ R) (pre ++ disc ((a, la) :: v) :: R') := by
  classical
  obtain ⟨w, hw, hwt⟩ := hd
  have h₁ : Alike Q d (pre ++ R) (pre ++ disc w :: R.erase (disc w)) :=
    .perm ((perm_cons_erase hw).append_left pre)
  have h₂ : ∀ u z, edge u z ∈ R → edge u z ∈ R.erase (disc w) := fun u z h =>
    (mem_erase_of_ne (by simp)).2 h
  obtain ⟨la, v, hv, rfl | rfl⟩ := exists_eq_cons hwt ht
  · exact ⟨la, v, _, hv, h₂, h₁⟩
  · refine ⟨la, v, _, hv, h₂, h₁.trans ?_⟩
    match v with
    | [] => exact .refl _
    | [q] => exact .rotate pre _ q [(a, la)]
    | _ :: _ :: _ => subst hv; simp at ht

/-- The two ends of an edge of a surface are different. -/
theorem ne_of_edge_mem {l : CellList α β} (h : l.IsNodal) {u z : ℕ}
    (he : edge u z ∈ l ∨ edge z u ∈ l) : u ≠ z := by
  rintro rfl
  rw [or_self] at he
  simpa [ends] using (nodup_flatten.1 h.nodup_ends).1 _ (mem_map_of_mem he)

/-- The slots and ends of a surface with a disc and an edge in front. -/
theorem front_data {a : ℕ} {la : Option L} {v : List (ℕ × Option L)} {R : CellList α β}
    (h : CellList.IsNodal (disc ((a, la) :: v) :: edge y a :: R)) :
    (a :: (v.map Prod.fst ++ CellList.slots R)).Nodup ∧ (y :: a :: R.flatMap ends).Nodup ∧
      (y :: a :: R.flatMap ends).Perm (a :: (v.map Prod.fst ++ CellList.slots R)) := by
  have h₁ := h.nodup_slots
  have h₂ := h.ends_perm
  have h₃ := h₂.symm.nodup h₁
  simp only [CellList.slots, flatMap_cons, word, ends, map_append, map_cons, nil_append,
    cons_append] at h₁ h₂ h₃
  exact ⟨h₁, h₃, h₂⟩

/-- Putting the other slot of a strip in place of the slot that its edge leads to is, up to a
renaming, the same as moving the item at that other slot along the edge. -/
theorem map_mapEnds_eq_plug {a b : ℕ} {la lb : Option L} {R : CellList α β}
    (h : CellList.IsNodal (disc [(a, la), (b, lb)] :: edge y a :: R)) :
    (R.map (mapEnds fun x => if x = b then y else x)).map (mapSlots (Equiv.swap b y)) =
      R.map (plug y [b]) := by
  obtain ⟨h₁, h₂, -⟩ := front_data h
  simp only [map_cons, map_nil, singleton_append, nodup_cons, mem_cons, not_or] at h₁ h₂
  rw [map_map]
  refine map_congr_left fun x hx => mapSlots_mapEnds_eq (fun q hq => ?_) fun e he => ?_
  · have hb : q.1 ≠ b := fun e => h₁.2.1 (e ▸ mem_map_of_mem (mem_flatMap.2 ⟨x, hx, hq⟩))
    by_cases hq' : q.1 = y
    · simp [hq']
    · rw [if_neg hq', Equiv.swap_apply_of_ne_of_ne hb hq']
  · have hy : e ≠ y := fun e' => h₂.1.2 (e' ▸ mem_flatMap.2 ⟨x, hx, he⟩)
    by_cases hb : e = b
    · simp [hb]
    · simp [hb, Equiv.swap_apply_of_ne_of_ne hb hy]

/-- Absorbing a strip gives a surface. -/
theorem isNodal_plug_single {a b : ℕ} {la lb : Option L} {R : CellList α β}
    (h : CellList.IsNodal (disc [(a, la), (b, lb)] :: edge y a :: R)) (hy : y ≠ b) :
    CellList.IsNodal (R.map (plug y [b])) :=
  map_mapEnds_eq_plug h ▸
    (CellList.IsNodal.absorb_bivalent (l₁ := R) h hy).map_slots (Equiv.swap b y)

/-- Any rotation of a disc of a surface gives a surface. -/
theorem isNodal_rotate_append {pre post : CellList α β} (v v' : List (ℕ × Option L))
    (h : CellList.IsNodal (pre ++ disc (v ++ v') :: post)) :
    CellList.IsNodal (pre ++ disc (v' ++ v) :: post) := by
  induction v generalizing v' with
  | nil => simpa using h
  | cons q v ih => simpa using ih (v' ++ [q]) (by simpa using h.rotate)

/-- Filling a slot with a unit gives a surface, if no dimension is lost. -/
theorem isNodal_plug_nil {a : ℕ} {la : Option L} {R : CellList α β}
    (h : CellList.IsNodal (disc [(a, la)] :: edge y a :: R))
    (hd : ∀ x ∈ R, (plug y [] x).degree d = x.degree d) :
    CellList.IsNodal (R.map (plug y [])) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := front_data h
  have hya : y ≠ a := fun e => by simp [e] at h₂
  have hy : y ∈ R.slots := by simpa [hya] using h₃.subset mem_cons_self
  rw [CellList.slots, map_flatMap] at hy
  obtain ⟨x, hx, hyx⟩ := mem_flatMap.1 hy
  have hdx := hd x hx
  cases x with
  | annulus c w =>
    have := length_substWord_nil_lt hyx
    simp [plug, degree, cellDim, detCount, word] at hdx this
    omega
  | disc w =>
    replace hyx : y ∈ w.map Prod.fst := hyx
    have hw : w.length ≤ 3 := by
      have := length_substWord_nil_lt hyx
      by_cases hw : w.length = 1
      · omega
      · rw [plug_disc hw] at hdx
        simp [degree, cellDim, detCount] at hdx
        omega
    obtain ⟨R', p⟩ : ∃ R', R.Perm (disc w :: R') := ⟨_, perm_cons_erase hx⟩
    have hS : CellList.IsNodal (disc [(a, la)] :: edge y a :: disc w :: R') :=
      h.of_perm ((p.cons _).cons _)
    have hn := hS.nodup_slots
    simp only [CellList.slots, flatMap_cons, word, map_append, nil_append] at hn
    replace hn := (nodup_append.1 hn).2.1
    have hyR : y ∉ CellList.slots R' := fun hy' => disjoint_of_nodup_append hn hyx hy'
    suffices H : CellList.IsNodal (plug y [] (disc w) :: R') by
      refine H.of_perm ((Perm.of_eq ?_).trans (p.map (plug y [])).symm)
      rw [map_cons, map_plug_eq_self hyR]
    obtain ⟨⟨y, ly⟩, hq, rfl⟩ := mem_map.1 hyx
    obtain ⟨v, v', rfl⟩ := append_of_mem hq
    change CellList.IsNodal (plug y [] (disc (v ++ (y, ly) :: v')) :: R')
    have hv : y ∉ (v' ++ v).map Prod.fst := by
      have := (nodup_append.1 hn).1
      rw [map_append, map_cons, nodup_middle, nodup_cons] at this
      simpa [or_comm] using this.1
    have hS' : CellList.IsNodal
        (disc [(a, la)] :: edge y a :: disc ((y, ly) :: (v' ++ v)) :: R') :=
      isNodal_rotate_append (pre := [disc [(a, la)], edge y a]) v ((y, ly) :: v') hS
    have hr : (v' ++ v).length ≤ 2 := by simp at hw ⊢; omega
    have fin (hne : v' ++ v ≠ []) (h : CellList.IsNodal (disc (v' ++ v) :: R')) :
        CellList.IsNodal (plug y [] (disc (v ++ (y, ly) :: v')) :: R') := by
      have := length_pos_iff.2 hne
      simp at this
      rw [plug_disc (by simp; omega), substWord_append, substWord_cons, if_pos rfl, map_nil,
        nil_append, substWord_eq_self fun h => hv (by simp_all),
        substWord_eq_self fun h => hv (by simp_all)]
      exact isNodal_rotate_append (pre := []) _ _ h
    generalize hvv : v' ++ v = u at hr hS' fin hv
    match u, hr with
    | [], _ =>
      obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.1 hvv
      cases ly with
      | none => exact absurd rfl (CellList.IsNodal.unitPair_label hS')
      | some l => simpa [plug, substWord] using CellList.IsNodal.absorb_unitPair hS'
    | [(r, lr)], _ =>
      have hl := hS'.unit_labels (v := []) (a := y) (la := ly) (lb := la) (b := a) (w := [(r, lr)])
        (x := disc [(y, ly), (r, lr)]) (by simp) (by simp) (by simp) rfl (by simp)
      obtain ⟨rfl, rfl⟩ : la = ly ∧ la = lr := by simpa [eq_comm] using hl
      have hn' := hS'.nodup_slots
      simp only [CellList.slots, flatMap_cons, word, map_cons, nil_append, nodup_cons, mem_cons,
        cons_append, not_or] at hn'
      have hS₁ : CellList.IsNodal
          ([disc [(y, la), (r, la)]] ++ edge y a :: disc [(a, la)] :: R') :=
        hS'.of_perm (((Perm.swap _ _ _).cons _).trans ((Perm.swap _ _ _).trans
          ((Perm.swap _ _ _).cons _)))
      have hS₂ := isNodal_plug_single hS₁.reverse hn'.1.2.1
      rw [map_cons, map_plug_eq_self hn'.1.2.2] at hS₂
      exact fin (by simp) (by simpa [plug, substWord] using hS₂)
    | [r, s], _ => exact fin (by simp) (CellList.IsNodal.absorb_unit hS')
  | _ => simp [word] at hyx

/-- **Contractions give surfaces** if no dimension is lost. -/
theorem isNodal_plug {a : ℕ} {la : Option L} {v : List (ℕ × Option L)} {R : CellList α β}
    (h : CellList.IsNodal (disc ((a, la) :: v) :: edge y a :: R)) (hv : v.length ≤ 1)
    (hy : y ∉ v.map Prod.fst) (hd : ∀ x ∈ R, (plug y (v.map Prod.fst) x).degree d = x.degree d) :
    CellList.IsNodal (R.map (plug y (v.map Prod.fst))) := by
  match v, hv with
  | [], _ => exact isNodal_plug_nil h hd
  | [(b, lb)], _ => exact isNodal_plug_single h (by simpa using hy)

/-- Loose places are compatible with renaming. -/
theorem IsLoose.rename {a : ℕ} {l : CellList α β} (h : IsLoose l a t y) (σ : Equiv.Perm ℕ) :
    IsLoose (l.map (mapSlots σ)) (σ a) (t.map σ) (σ y) where
  length_le := by simpa using h.length_le
  disc := by
    obtain ⟨w, hw, hwt⟩ := h.disc
    exact ⟨_, mem_map_of_mem hw, by simpa [Function.comp_def] using hwt.map σ⟩
  edge := h.edge.imp mem_map_of_mem mem_map_of_mem
  notMem := by simpa using h.notMem
  mark e c q v hx := by
    obtain ⟨x, hx, hxq⟩ := mem_map.1 hx
    cases x with
    | annulus c' w =>
      cases w with
      | nil => simp [mapSlots] at hxq
      | cons r w =>
        simp only [mapSlots, map_cons, annulus.injEq, cons.injEq] at hxq
        rw [← hxq.2.1]
        simpa using h.mark (by simpa using e) c' r w hx
    | _ => simp [mapSlots] at hxq

end FurtherTheory.Costello
