/-
The stable cell that a surface list stands for.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Confluence

/-!
# Stabilisation of cells

A function `g` on stable cells with the signs of changes of representative extends to all lists by
contracting loose places one after the other: `stabilise d m g`.  It respects every relation between
cells.

## Main definitions

* `FurtherTheory.Costello.stabilise`: the value of `g` on the stable cell that a list stands for.

## Main results

* `FurtherTheory.Costello.isStabilised`: the stabilisation is well defined.
* `FurtherTheory.Costello.stabilise_relation`: it respects the relations between cells.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d m : ℤ} {n : ℕ}
variable {y a : ℕ} {t : List ℕ}

/-- Contractions are compatible with renaming. -/
theorem contract_rename {f : CellList α β → Q} {l : CellList α β} (σ : Equiv.Perm ℕ)
    (hf : IsKoszul d n f) (hr : ∀ l : CellList α β, l.length = n → f (l.map (mapSlots σ)) = f l)
    (hl : l.length = n + 2) (h : l.IsNodal) (hp : IsLoose l a t y) :
    contract d (σ a) (t.map σ) (σ y) f (l.map (mapSlots σ)) = contract d a t y f l := by
  have hp' := hp.rename σ
  have hF := (hf.contract hp'.length_le
    (ne_of_edge_mem (h.map_slots σ) hp'.edge)).rename σ
  have hG := hf.contract hp.length_le (ne_of_edge_mem h hp.edge)
  obtain ⟨la, v, R, rfl, hE, hA⟩ := exists_front_disc (Q := Q) (d := d) [] hp.length_le hp.disc
  obtain ⟨R, hA'⟩ := exists_front_edge (Q := Q) (d := d) [disc ((a, la) :: v)]
    (hp.edge.imp (hE _ _) (hE _ _))
  replace hA := hA.trans hA'
  simp only [nil_append, singleton_append] at hA
  refine hA.eq _ _ (hl ▸ hF) (hl ▸ hG) ?_
  replace h := hA.isNodal h
  have h' := h.map_slots σ
  obtain rfl : n = R.length := by simpa using hl.symm.trans hA.length_eq
  simp only [map_cons, mapSlots, Prod.map, id] at h' ⊢
  obtain ⟨h₁, h₂, -⟩ := front_data h
  obtain ⟨h₁', h₂', -⟩ := front_data h'
  simp only [nodup_cons, mem_append, not_or] at h₁ h₂ h₁' h₂'
  have e : (R.map (mapSlots σ)).map (plug (σ y) ((v.map Prod.fst).map σ)) =
      (R.map (plug y (v.map Prod.fst))).map (mapSlots σ) := by
    generalize v.map Prod.fst = t
    rw [map_map, map_map]
    exact map_congr_left fun x _ => plug_mapSlots σ x
  rw [contract_eq (by simp [Function.comp_def]) h₁'.1.2 h₂'.2.1,
    contract_eq (by simp) h₁.1.2 h₂.2.1, plugged, plugged, e, hr _ (by simp)]
  refine if_congr ?_ rfl rfl
  rw [forall_mem_map]
  exact forall₂_congr fun x _ => by rw [plug_mapSlots, degree_mapSlots, degree_mapSlots]

variable (d m) in
open Classical in
/-- The value of `g` on the stable cell that a list stands for, with its sign, or zero. -/
noncomputable def stabilise (g : CellList α β → Q) : ℕ → CellList α β → Q
  | n + 2, l =>
    if h : (l.IsNodal ∧ l.degree d = m) ∧ ∃ p : ℕ × List ℕ × ℕ, IsLoose l p.1 p.2.1 p.2.2 then
      contract d h.2.choose.1 h.2.choose.2.1 h.2.choose.2.2 (stabilise g n) l
    else g l
  | _, l => g l

/-- The stabilisation of lists of `n` items is well defined. -/
structure IsStabilised (d m : ℤ) (g : CellList α β → Q) (n : ℕ) : Prop where
  koszul : IsKoszul d n (stabilise d m g n)
  rename : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), l.length = n →
    stabilise d m g n (l.map (mapSlots σ)) = stabilise d m g n l
  isLoose : ∃ f : CellList α β → Q, ∀ (l : CellList α β) (a t y), l.length = n → l.IsNodal →
    l.degree d = m → IsLoose l a t y → stabilise d m g n l = contract d a t y f l

variable {g : CellList α β → Q} {l l' : CellList α β}

/-- Every loose place computes the stabilisation. -/
theorem IsStabilised.eq_contract (h : IsStabilised d m g n) (hl : l.length = n + 2)
    (hs : l.IsNodal) (hm : l.degree d = m) (hp : IsLoose l a t y) :
    stabilise d m g (n + 2) l = contract d a t y (stabilise d m g n) l := by
  have hc : (l.IsNodal ∧ l.degree d = m) ∧ ∃ p : ℕ × List ℕ × ℕ, IsLoose l p.1 p.2.1 p.2.2 :=
    ⟨⟨hs, hm⟩, (a, t, y), hp⟩
  obtain ⟨f, hf⟩ := h.isLoose
  rw [stabilise, dif_pos hc]
  exact contract_eq_contract h.koszul h.rename hf hl hs hm hc.2.choose_spec hp

/-- Nothing happens to a list without loose places. -/
theorem stabilise_of_not (hc : ¬ ((l.IsNodal ∧ l.degree d = m) ∧ ∃ a t y, IsLoose l a t y)) :
    stabilise d m g n l = g l := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    rw [stabilise, dif_neg]
    rintro ⟨h, p, hp⟩
    exact hc ⟨h, _, _, _, hp⟩

/-- A sign seen by all functions with the signs of changes of representative. -/
theorem IsStabilised.eq_smul (h : IsStabilised d m g n) (hg : IsKoszul d (n + 2) g)
    (hA : Alike Q d l l') (hA' : Alike Q d l' l) (hl : l.length = n + 2) {u : ℤˣ}
    (hu : ∀ F : CellList α β → Q, IsKoszul d (n + 2) F → F l = u • F l') :
    stabilise d m g (n + 2) l = u • stabilise d m g (n + 2) l' := by
  by_cases hc : (l.IsNodal ∧ l.degree d = m) ∧ ∃ a t y, IsLoose l a t y
  · obtain ⟨⟨hs, hm⟩, a, t, y, hp⟩ := hc
    rw [h.eq_contract hl hs hm hp, h.eq_contract (hA.length_eq.symm.trans hl) (hA.isNodal hs)
      (hA.degree_eq.trans hm) (hA.isLoose _ _ _ hp)]
    exact hu _ (h.koszul.contract hp.length_le (ne_of_edge_mem hs hp.edge))
  · rw [stabilise_of_not hc, stabilise_of_not]
    · exact hu _ hg
    · rintro ⟨⟨hs, hm⟩, a, t, y, hp⟩
      exact hc ⟨⟨hA'.isNodal hs, hA'.degree_eq.trans hm⟩, _, _, _, hA'.isLoose _ _ _ hp⟩

/-- A loose place has a disc and an edge. -/
theorem IsLoose.two_le (h : IsLoose l a t y) : 2 ≤ l.length := by
  obtain ⟨w, hw, -⟩ := h.disc
  have he := h.edge
  match l with
  | [] => simp at hw
  | [x] =>
    rw [mem_singleton] at hw
    subst hw
    simp at he
  | _ :: _ :: _ => simp

/-- Renaming back. -/
theorem map_mapSlots_symm (σ : Equiv.Perm ℕ) (l : CellList α β) :
    (l.map (mapSlots σ)).map (mapSlots σ.symm) = l := by
  rw [map_map]
  refine (map_congr_left fun x _ => ?_).trans (map_id l)
  cases x <;> simp [mapSlots, Function.comp_def, Prod.map]

/-- **The stabilisation is well defined**, for every function on cells that changes by the signs of
changes of representative. -/
theorem isStabilised (hg : ∀ n, IsKoszul d n g)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), g (l.map (mapSlots σ)) = g l) :
    ∀ n, IsStabilised d m g n
  | 0 => ⟨hg 0, fun l σ _ => hr l σ, 0, fun l a t y hl _ _ hp => by
      have := hp.two_le; omega⟩
  | 1 => ⟨hg 1, fun l σ _ => hr l σ, 0, fun l a t y hl _ _ hp => by
      have := hp.two_le; omega⟩
  | n + 2 => by
    have ih := isStabilised hg hr n
    refine ⟨⟨fun pre post x y h => ?_, fun pre post q v h => ?_, fun pre post a b h => ?_⟩,
      fun l σ hl => ?_, stabilise d m g n, fun l a t y hl hs hm hp => ih.eq_contract hl hs hm hp⟩
    · exact ih.eq_smul (hg _) (.perm ((Perm.swap _ _ _).append_left pre))
        (.perm ((Perm.swap _ _ _).append_left pre)) (by simp; omega)
        fun F hF => hF.exchange pre post x y h
    · exact ih.eq_smul (hg _) (.rotate pre post q v) (.rotate_append pre post v [q])
        (by simp; omega) fun F hF => hF.rotate pre post q v h
    · exact ih.eq_smul (hg _) (.reverse pre post a b) (.reverse pre post b a) (by simp; omega)
        fun F hF => hF.reverse pre post a b h
    · by_cases hc : (l.IsNodal ∧ l.degree d = m) ∧ ∃ a t y, IsLoose l a t y
      · obtain ⟨⟨hs, hm⟩, a, t, y, hp⟩ := hc
        rw [ih.eq_contract hl hs hm hp, ih.eq_contract (by simpa using hl) (hs.map_slots σ)
          ?_ (hp.rename σ)]
        · exact contract_rename σ ih.koszul (fun l h => ih.rename l σ h) hl hs hp
        · exact (CellRelation.rename l σ).degree_eq one_ne_zero |>.trans hm
      · rw [stabilise_of_not hc, stabilise_of_not, hr]
        rintro ⟨⟨hs, hm⟩, a, t, y, hp⟩
        rw [← map_mapSlots_symm σ l] at hc
        exact hc ⟨⟨hs.map_slots σ.symm,
          ((CellRelation.rename _ σ.symm).degree_eq one_ne_zero).trans hm⟩, _, _, _,
            hp.rename σ.symm⟩

/-- The slots of the first item. -/
theorem slots_cons (x : Item α β) (l : CellList α β) :
    CellList.slots (x :: l) = x.word.map Prod.fst ++ l.slots := by
  simp [CellList.slots]

/-- The slots of two lists. -/
theorem slots_append (l l' : CellList α β) : CellList.slots (l ++ l') = l.slots ++ l'.slots := by
  simp [CellList.slots]

/-- An item of a surface has no slot twice. -/
theorem nodup_word (h : l.IsNodal) {x : Item α β} (hx : x ∈ l) : (x.word.map Prod.fst).Nodup :=
  (nodup_flatten.1 (CellList.slots_eq_flatten l ▸ h.nodup_slots)).1 _ (mem_map.2 ⟨x, hx, rfl⟩)

/-- A unit at a slot other than the marked point of an annulus is a loose place. -/
theorem isLoose_unit {pre post : CellList α β} {b : ℕ} {lb : Option L} {x : Item α β}
    (hs : CellList.IsNodal (pre ++ disc [(b, lb)] :: edge a b :: x :: post))
    (hx : a ∈ x.word.map Prod.fst) (hx' : ∀ c q v, x = annulus c (q :: v) → q.1 ≠ a) :
    IsLoose (pre ++ disc [(b, lb)] :: edge a b :: x :: post) b [] a ∧ a ∉ pre.slots ∧
      a ∉ post.slots := by
  have p : (pre ++ disc [(b, lb)] :: edge a b :: x :: post).Perm
      (x :: disc [(b, lb)] :: edge a b :: (pre ++ post)) :=
    (perm_append_comm_assoc pre [disc [(b, lb)], edge a b, x] post).trans
      (((Perm.swap _ _ _).cons _).trans (Perm.swap _ _ _))
  have hn : a ∉ CellList.slots (pre ++ post) := fun ha => by
    have := (hs.of_perm p).nodup_slots
    rw [slots_cons, slots_cons, slots_cons] at this
    exact disjoint_of_nodup_append this hx (mem_append_right _ (mem_append_right _ ha))
  rw [slots_append, mem_append, not_or] at hn
  refine ⟨⟨by simp, ⟨[(b, lb)], by simp, by simp⟩, by simp, by simp, fun _ c q v hq e => ?_⟩, hn⟩
  rcases mem_cons.1 (p.subset hq) with hq | hq
  · exact hx' c q v hq.symm e
  · simp only [mem_cons, reduceCtorEq, false_or] at hq
    have : a ∈ CellList.slots (pre ++ post) := mem_slots hq (by simp [word, e])
    rw [slots_append, mem_append] at this
    tauto

open Classical in
/-- A unit forgets the slot it is glued to, or gives zero. -/
theorem stabilise_unit (hg : ∀ n, IsKoszul d n g)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), g (l.map (mapSlots σ)) = g l)
    {pre post : CellList α β} {b : ℕ} {lb : Option L} {x : Item α β}
    (hs : CellList.IsNodal (pre ++ disc [(b, lb)] :: edge a b :: x :: post))
    (hm : CellList.degree (pre ++ disc [(b, lb)] :: edge a b :: x :: post) d = m)
    (hx : a ∈ x.word.map Prod.fst) (hx' : ∀ c q v, x = annulus c (q :: v) → q.1 ≠ a) :
    stabilise d m g (pre ++ disc [(b, lb)] :: edge a b :: x :: post).length
        (pre ++ disc [(b, lb)] :: edge a b :: x :: post) =
      if (plug a [] x).degree d = x.degree d then
        stabilise d m g (pre ++ plug a [] x :: post).length (pre ++ plug a [] x :: post)
      else 0 := by
  have key := isStabilised (m := m) hg hr (pre.length + post.length + 1)
  obtain ⟨hloose, hn⟩ := isLoose_unit hs hx hx'
  have hl : (pre ++ disc [(b, lb)] :: edge a b :: x :: post).length =
      pre.length + post.length + 1 + 2 := by simp; omega
  rw [hl, key.eq_contract hl hs hm hloose]
  have hp := IsKoszul.pair_front (pair_small (q := (b, lb)) (v := []) (y := a) (a := b) (d := d)
    (by simp)) (x :: post) pre
    (key.koszul.contract hloose.length_le (ne_of_edge_mem hs hloose.edge)) (by simp; omega)
  obtain ⟨h₁, h₂, -⟩ := front_data (v := []) (R := pre ++ x :: post)
    (hs.of_perm (perm_append_comm_assoc pre [disc [(b, lb)], edge a b] (x :: post)))
  simp only [map_nil, nil_append, nodup_cons] at h₁ h₂
  have hself : ∀ R : CellList α β, a ∉ R.slots → ∀ z ∈ R, (plug a [] z).degree d = z.degree d :=
    fun R hR z hz => by rw [plug_eq_self fun ha => hR (mem_slots hz ha)]
  have hl' : (pre ++ plug a [] x :: post).length = pre.length + post.length + 1 := by
    simp; omega
  rw [hp, contract_eq (by simp) h₁.1 h₂.2.1, plugged, map_append, map_cons, map_plug_eq_self hn.1,
    map_plug_eq_self hn.2, hl']
  refine if_congr ?_ rfl rfl
  simp only [mem_append, mem_cons, or_imp, forall_and, forall_eq]
  exact ⟨fun h => h.2.1, fun h => ⟨hself _ hn.1, h, hself _ hn.2⟩⟩

/-- The stabilisation respects the relations between cells. -/
theorem stabilise_relation (hg : ∀ n, IsKoszul d n g)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), g (l.map (mapSlots σ)) = g l)
    (hs : l.IsNodal) (hm : l.degree d = m) {c : ℤ} (h : CellRelation d l c l') :
    stabilise d m g l.length l = c • stabilise d m g l'.length l' := by
  have key := isStabilised (m := m) hg hr
  cases h with
  | rename _ f => rw [length_map, (key _).rename l f rfl, one_smul]
  | exchange pre post x y =>
    rw [show (pre ++ y :: x :: post).length = (pre ++ x :: y :: post).length by simp]
    exact (key _).koszul.exchange pre post x y (by simp; omega)
  | rotate pre post q v =>
    rw [show (pre ++ disc (v ++ [q]) :: post).length =
      (pre ++ disc (q :: v) :: post).length by simp]
    exact (key _).koszul.rotate pre post q v (by simp; omega)
  | reverse pre post a b =>
    rw [show (pre ++ edge b a :: post).length = (pre ++ edge a b :: post).length by simp]
    exact (key _).koszul.reverse pre post a b (by simp; omega)
  | absorbBivalent pre post a b y la lb h =>
    have hp : IsLoose (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post) a [b] y :=
      ⟨by simp, ⟨[(a, la), (b, lb)], by simp, by simp⟩, by simp, by simpa using h, by simp⟩
    have hl : (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post).length =
        (pre ++ post).length + 2 := by simp; omega
    have hs' := hs.of_perm (perm_append_comm_assoc pre [disc [(a, la), (b, lb)], edge y a] post)
    obtain ⟨h₁, h₂, -⟩ := front_data (R := pre ++ post) hs'
    simp only [nodup_cons, mem_append, not_or] at h₁ h₂
    rw [hl, (key _).eq_contract hl hs hm hp, IsKoszul.pair_front (pair_small (by simp)) post pre
      ((key _).koszul.contract hp.length_le (ne_of_edge_mem hs hp.edge)) (by simp),
      contract_eq (by simp) h₁.1.2 h₂.2.1, plugged_single,
      ← map_mapEnds_eq_plug (R := pre ++ post) hs', (key _).rename _ _ (by simp), length_map,
      one_smul]
  | absorbUnit pre post a b la lb q r =>
    have hn := nodup_word hs (x := disc [(a, la), q, r]) (by simp)
    have e : plug a [] (disc [(a, la), q, r] : Item α β) = disc [q, r] := by
      rw [plug_disc (by simp), substWord_cons, if_pos rfl, map_nil, nil_append, substWord_eq_self]
      exact (nodup_cons.1 hn).1
    rw [stabilise_unit hg hr hs hm (by simp [word]) (by simp), e, if_pos, one_smul]
    rw [degree_small (by simp)]
    simp [degree, cellDim, detCount]
  | absorbUnitPair pre post a b l lb =>
    have e : plug a [] (disc [(a, some l)] : Item α β) = freeDisc l := by simp [plug, substWord]
    rw [stabilise_unit hg hr hs hm (by simp [word]) (by simp), e, if_pos, one_smul]
    simp [degree, cellDim, detCount]
  | unitAtDisc pre post a b la lb w h =>
    rw [stabilise_unit hg hr hs hm (by simp [word]) (by simp), if_neg, zero_smul]
    have := length_substWord_nil_lt (y := a) (w := (a, la) :: w) (by simp)
    rw [plug_disc (by rw [length_cons]; omega)]
    simp only [length_cons, degree, cellDim, detCount] at this ⊢
    omega
  | unitAtAnnulus pre post a b la lb c v w h =>
    have hn := nodup_word hs (x := annulus c (v ++ (a, la) :: w)) (by simp)
    rw [stabilise_unit hg hr hs hm (by simp [word]) ?_, if_neg, zero_smul]
    · have := length_substWord_nil_lt (y := a) (w := v ++ (a, la) :: w) (by simp)
      simp only [plug, degree, cellDim, detCount]
      omega
    · rintro _ q u hq rfl
      match v with
      | r :: v =>
        simp only [cons_append, annulus.injEq, cons.injEq] at hq
        simp [word, hq.2.1] at hn

end FurtherTheory.Costello
