/-
A list that presents a surface satisfies the conditions on lists of cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Canon.Lemmas.ChainFactorization.Cellular.Nodal
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Arcs
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Matching
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Rims

/-!
# Lists that present surfaces

The slots of a list that presents a surface are the special points, with two more for each cut that
ends on a free boundary and for each exceptional annulus.  The branes on both sides of a special
point are those that the boundaries and the nodes prescribe, because the label of an arc between two
special points is constant.

## Main results

* `FurtherNotions.SurfaceStrata.Presents.isSurface`: the conditions on the list.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β} {l : CellList α β}

/-- The brane before a point of a circle that the word of an item passes through is the label just
before that point. -/
theorem labelBefore_eq (hn : l.slots.Nodup) {x} (hx : x ∈ l) {F v : Circle → L} {ζ : Circle}
    {q : List (ℕ × Circle)} (hw : x.word = q.map fun p => (p.1, some (v p.2)))
    (hv : ∀ ξ, After F ξ (v ξ))
    (hq : (q.map Prod.snd).Pairwise fun y z => Circle.angleDiff ζ y < Circle.angleDiff ζ z)
    (hs : ∀ ξ ∉ q.map Prod.snd, ∃ l, Before F ξ l ∧ After F ξ l) {p : ℕ × Circle} (hp : p ∈ q)
    {b : L} (hb : Before F p.2 b) : l.labelBefore p.1 = some b := by
  obtain ⟨u, u', rfl⟩ := List.append_of_mem hp
  have hr : (u ++ p :: u') ~r (p :: (u' ++ u)) := List.isRotated_append
  obtain h | ⟨w, t, ht⟩ := List.eq_nil_or_concat (p :: (u' ++ u))
  · exact absurd h (List.cons_ne_nil _ _)
  rw [List.concat_eq_append] at ht
  have htq : t ∈ u ++ p :: u' := hr.mem_iff.2 (ht ▸ List.mem_concat_self)
  have hw' : x.word.map Prod.fst = (u ++ p :: u').map Prod.fst := by
    rw [hw, List.map_map]
    rfl
  have hnext : l.next t.1 = p.1 := by
    rw [CellList.next_apply_of_mem_word hn hx (hw' ▸ List.mem_map_of_mem htq), hw',
      List.formPerm_eq_of_isRotated (hw' ▸ CellItem.nodup_word hn hx) (hr.map _), ht]
    cases w with
    | nil => simp [(List.cons.inj ht).1]
    | cons => simp [(List.cons.inj ht).1]
  rw [← hnext, CellList.labelBefore_next, CellList.labelAfter_eq hn hx (v := some (v t.2))
    (hw ▸ List.mem_map_of_mem htq)]
  refine congrArg some (eq_of_last_arc (ζ := p.2) (p := t.2) (fun ξ hξ => hs ξ fun h => ?_) (hv _)
    hb)
  have h1 := pairwise_of_isRotated hq (hr.map Prod.snd)
  rw [← List.map_cons, ht, List.map_append, List.pairwise_append] at h1
  have h2 := (hr.map Prod.snd).mem_iff.1 h
  rw [ht, List.map_append, List.mem_append] at h2
  obtain h2 | h2 := h2
  · exact (h1.2.2 ξ h2 t.2 (by simp)).not_gt hξ
  · obtain rfl : ξ = t.2 := by simpa using h2
    exact hξ.false

theorem sum_singleton_fin (n : ℕ) : ∑ o : Fin n, ({o} : Multiset (Fin n)) = List.finRange n :=
  (sum_singleton _ _).trans (Multiset.map_id' _)

theorem sum_nil {X : Type*} (n : ℕ) : ∑ _ : Fin n, (([] : List X) : Multiset X) = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

namespace Reading

variable (R : Reading S l) {i : Fin S.holes}

/-- The branes on both sides of the points of a boundary circle. -/
theorem labels_of_word (hi : i ∉ range S.closedOut) {x} (hx : x ∈ l) {ζ : Circle}
    {q : List (ℕ × Circle)} (hw : x.word = q.map fun p => (p.1, some (R.brane i p.2)))
    (hq : (q.map Prod.snd).Pairwise fun y z => Circle.angleDiff ζ y < Circle.angleDiff ζ z)
    (hs : ∀ s, (place S s).1 = i → (place S s).2 ∈ q.map Prod.snd) {p : ℕ × Circle} (hp : p ∈ q) :
    l.labelAfter p.1 = some (R.brane i p.2) ∧
      ∀ b, Before (fun η => S.label (i, η)) p.2 b → l.labelBefore p.1 = some b := by
  refine ⟨CellList.labelAfter_eq R.nodup hx (hw ▸ List.mem_map_of_mem hp), fun b hb =>
    labelBefore_eq R.nodup hx hw (R.after i hi) hq (fun ξ hξ => ?_) hp hb⟩
  refine ⟨_, before_and_after (S.label_locallyConstant i ξ hi ?_)⟩
  rintro ⟨s, hs'⟩
  exact hξ (by simpa [hs'] using hs s (congrArg Prod.fst hs'))

/-- The word of the special points on a boundary circle. -/
theorem map_letter {w : List (Special S)} {ζ : Circle} (hw : IsRim S i ζ w) :
    w.map (letter S R.slot R.brane) =
      (w.map fun s => (R.slot s, (place S s).2)).map fun p => (p.1, some (R.brane i p.2)) := by
  rw [List.map_map]
  exact List.map_congr_left fun s hs => by simp [letter, (hw.2 s).1 hs]

theorem labels (hi : i ∈ R.hole) :
    (∀ s, (place S s).1 = i → l.labelAfter (R.slot s) = some (R.brane i (place S s).2) ∧
      ∀ b, Before (fun η => S.label (i, η)) (place S s).2 b → l.labelBefore (R.slot s) = some b) ∧
    ∀ x ∈ R.items i, ∀ a b, Joins x a b → l.labelAfter a = l.labelBefore b := by
  have hd := R.describes i hi
  have hm {x} : x ∈ R.items i → x ∈ l := R.mem_of_mem_items hi
  have hi' := hd.notMem_closedOut
  have key {x ζ w} (hx : x ∈ l) (hw : IsRim S i ζ w)
      (h : x.word = w.map (letter S R.slot R.brane)) {s} (hs : (place S s).1 = i) :=
    R.labels_of_word hi' hx (h.trans (R.map_letter hw))
      (by simpa [List.map_map, Function.comp_def, List.pairwise_map] using hw.1)
      (fun s hs => List.mem_map.2 ⟨_, List.mem_map_of_mem ((hw.2 s).2 hs), rfl⟩)
      (List.mem_map_of_mem (f := fun s => (R.slot s, (place S s).2)) ((hw.2 s).2 hs))
  generalize R.items i = g at hd hm
  cases hd with
  | freeDisc h hw => exact ⟨fun s hs => by simpa using (hw.2 s).2 hs, by simp [Joins]⟩
  | disc h hw => exact ⟨fun s hs => key (hm List.mem_cons_self) hw rfl hs, by simp [Joins]⟩
  | annulus h hw => exact ⟨fun s hs => key (hm List.mem_cons_self) hw rfl hs, by simp [Joins]⟩
  | @freeAnnulus c _ ζ w a b x h hw hζ hx =>
    have hA := hm List.mem_cons_self
    have hB := hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hne s (hs : (place S s).1 = i) : ζ ≠ (place S s).2 := fun e => hζ ⟨s, Prod.ext hs e.symm⟩
    have hw' := fun {p} => R.labels_of_word (p := p) hi' hA (ζ := ζ)
      (q := (a, ζ) :: w.map fun s => (R.slot s, (place S s).2))
      (congrArg (List.cons _) (R.map_letter hw)) (by
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun z hz => ?_, by
          simpa [List.map_map, Function.comp_def, List.pairwise_map] using hw.1⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
        rw [show Circle.angleDiff ζ ζ = 0 by simp [Circle.angleDiff]]
        exact Circle.angleDiff_pos (hne s ((hw.2 s).1 hs)))
      fun s hs => List.mem_cons_of_mem _
        (List.mem_map.2 ⟨_, List.mem_map_of_mem ((hw.2 s).2 hs), rfl⟩)
    refine ⟨fun s hs => hw' (List.mem_cons_of_mem _
      (List.mem_map_of_mem (f := fun s => (R.slot s, (place S s).2)) ((hw.2 s).2 hs))), ?_⟩
    have hb : l.next b = b :=
      (CellList.next_apply_of_mem_word R.nodup hB (a := b) (by simp [CellItem.word])).trans
        (by simp [CellItem.word])
    have hB' : l.labelAfter b = some (R.brane i ζ) :=
      CellList.labelAfter_eq R.nodup hB List.mem_cons_self
    have hs := before_and_after (S.label_locallyConstant i ζ hi' hζ)
    have ha := hw' (p := (a, ζ)) List.mem_cons_self
    have ha' := ha.2 _ hs.1
    rw [hs.2.unique (R.after i hi' ζ)] at ha'
    have hb' : l.labelBefore b = some (R.brane i ζ) := by
      rw [← hB', ← CellList.labelBefore_next, hb]
    intro y hy c d hcd
    obtain rfl : y = x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain rfl | rfl | rfl := hy
      exacts [by simp [Joins] at hcd, rfl, by simp [Joins] at hcd]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcd.eq_or_eq hx
    exacts [ha.1.trans hb'.symm, hB'.trans ha'.symm]
  | @exceptional _ j a b x h hij hj hx =>
    refine ⟨fun s hs => absurd hs ((h.2.2 i mem_connectedComponent).2 s), fun y hy c d hcd => ?_⟩
    have hA := hm List.mem_cons_self
    have hn := CellItem.nodup_word R.nodup hA
    have ha : l.next a = b :=
      (CellList.next_apply_of_mem_word R.nodup hA (a := a) (by simp [CellItem.word])).trans
        (by simp [CellItem.word])
    have hb : l.next b = a :=
      (CellList.next_apply_of_mem_word R.nodup hA (a := b) (by simp [CellItem.word])).trans
        (by simp [CellItem.word])
    obtain rfl : y = x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hy.resolve_left fun e => by simp [e, Joins] at hcd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcd.eq_or_eq hx
    exacts [by rw [← ha, CellList.labelBefore_next], by rw [← hb, CellList.labelBefore_next]]

include R

/-- Every outgoing circle belongs to one annulus. -/
theorem annulus_perm : (l.filterMap CellItem.annulusIndex).Perm (List.finRange β.numClosed) := by
  classical
  let f (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :=
    x.annulusIndex.toList
  let P (i : Fin S.holes) (c : Fin β.numClosed) : Prop :=
    S.coords.point (S.closedOut c) ∈ connectedComponent (S.coords.point i)
  have key (i) (hi : i ∈ R.hole) : ((R.items i).flatMap f : Multiset (Fin β.numClosed)) =
      ∑ c with P i c, {c} := by
    have hd := R.describes i hi
    have hi' := hd.notMem_closedOut
    generalize R.items i = g at hd
    have hc {c ζ} (h : IsCutEnd S c i ζ) : ∑ c' with P i c', ({c'} : Multiset _) = {c} := by
      have h (c') : P i c' ↔ c' = c := ((h.1 _).trans (or_iff_right fun e => hi' ⟨c', e⟩)).trans
        S.closedOut.injective.eq_iff
      rw [Finset.filter_congr fun c' _ => h c', Finset.filter_eq', if_pos (Finset.mem_univ c),
        Finset.sum_singleton]
    have h0 (h : ∀ c, ¬ P i c) : ∑ c' with P i c', ({c'} : Multiset _) = 0 := by
      rw [Finset.filter_false_of_mem fun c _ => h c, Finset.sum_empty]
    cases hd with
    | freeDisc h | disc h => exact (h0 fun c hc => hi' ⟨c, h.2 _ hc⟩).symm
    | annulus h => exact (hc h).symm
    | freeAnnulus h _ _ hx =>
      rw [hc h]
      obtain rfl | rfl := hx <;> rfl
    | exceptional h _ _ hx =>
      rw [h0 fun c hc => (h.2.2 _ hc).1 ⟨c, rfl⟩]
      obtain rfl | rfl := hx <;> rfl
  have h0 (k) : (f (R.edge k) : Multiset (Fin β.numClosed)) = 0 := by
    obtain h | h := R.joins k <;> rw [h] <;> rfl
  have h1 : ∑ i ∈ R.hole, ∑ c with P i c, ({c} : Multiset _) = ∑ c, {c} := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun c => R.hole.filter (P · c)) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨i, ⟨hi, hic⟩, h⟩ := R.existsUnique_hole (S.coords.point (S.closedOut c))
    rw [Finset.sum_const, Finset.card_eq_one.2 ⟨i, Finset.ext fun j => ?_⟩, one_smul]
    have hP (j) : P j c ↔ S.coords.point j ∈ connectedComponent (S.coords.point (S.closedOut c)) :=
      ⟨fun h => connectedComponent_eq h ▸ mem_connectedComponent,
        fun h => show _ ∈ _ from connectedComponent_eq h ▸ mem_connectedComponent⟩
    rw [Finset.mem_filter, hP, Finset.mem_singleton]
    exact ⟨h j, fun e => e ▸ ⟨hi, hic⟩⟩
  rw [← Multiset.coe_eq_coe, List.filterMap_eq_flatMap_toList, R.coe_flatMap,
    Finset.sum_congr rfl key, h1, sum_singleton_fin, Finset.sum_eq_zero fun k _ => h0 k]
  exact (congrArg₂ _ (congrArg₂ _ (add_zero _) (sum_nil _)) (sum_nil _)).trans
    ((add_zero _).trans (add_zero _))

/-- What is collected from the marked open boundaries alone. -/
theorem coe_flatMap_open {X : Type*} (f : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen) → List X)
    (hf : ∀ x, x.openInIndex = none → x.openOutIndex = none → f x = []) :
    (l.flatMap f : Multiset X) = ∑ o, (f (.openIn o (R.slot (.inl o))) : Multiset X) +
      ∑ o, (f (.openOut o (R.slot (.inr (.inl o)))) : Multiset X) := by
  have h (i) (hi : i ∈ R.hole) : ((R.items i).flatMap f : Multiset X) = 0 :=
    congrArg Multiset.ofList (List.flatMap_eq_nil_iff.2 fun x hx =>
      have h := (R.describes i hi).of_mem hx
      hf x h.1 h.2.1)
  have h' (k) : (f (R.edge k) : Multiset X) = 0 := by
    obtain h | h := R.joins k <;> rw [h, hf _ rfl rfl] <;> rfl
  rw [R.coe_flatMap, Finset.sum_eq_zero h, Finset.sum_eq_zero fun k _ => h' k, zero_add, zero_add]

/-- Every incoming interval occurs once. -/
theorem openIn_perm :
    ((l.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α.numOpen) := by
  rw [← Multiset.coe_eq_coe, List.filterMap_eq_flatMap_toList, List.map_flatMap,
    R.coe_flatMap_open _ fun x h _ => by rw [h]; rfl]
  exact (congrArg₂ _ (sum_singleton_fin _) (sum_nil _)).trans (add_zero _)

/-- Every outgoing interval occurs once. -/
theorem openOut_perm :
    ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen) := by
  rw [← Multiset.coe_eq_coe, List.filterMap_eq_flatMap_toList, List.map_flatMap,
    R.coe_flatMap_open _ fun x _ h => by rw [h]; rfl]
  exact (congrArg₂ _ (sum_nil _) (sum_singleton_fin _)).trans (zero_add _)

/-- A disc with fewer than three slots meets only the edge of its own component. -/
theorem isStable : l.IsStable := by
  intro w hw hw3 a b hab hb
  obtain ⟨x, hx, h⟩ : ∃ x ∈ l, Joins x a b :=
    hab.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
  obtain ⟨i, hi, hwi⟩ := R.exists_mem_items hw rfl
  have hxi := R.mem_items_of_disc hi hwi hw3 hb hx h
  have hd := R.describes i hi
  have hm {x} : x ∈ R.items i → x ∈ l := R.mem_of_mem_items hi
  generalize R.items i = g at hwi hxi hd hm
  have hne {y} (hy : ∀ c d, ¬ Joins y c d) : x ≠ y := fun e => hy a b (e ▸ h)
  cases hd with
  | freeDisc | disc | annulus =>
    exact absurd (List.mem_singleton.1 hxi) (hne (by simp [Joins]))
  | @freeAnnulus c _ ζ v a' b' y _ _ _ h' =>
    have hA := hm List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwi hxi
    obtain rfl := (hxi.resolve_left (hne (by simp [Joins]))).resolve_right (hne (by simp [Joins]))
    obtain rfl : w = [(b', some (R.brane i ζ))] := by
      obtain e | e | e := hwi
      · cases e
      · simp [← e, Joins] at h
      · exact CellItem.disc.inj e
    obtain rfl := List.mem_singleton.1 hb
    refine .inr ⟨rfl, c, _, _, hA, ?_⟩
    obtain ⟨e, -⟩ | ⟨e, e'⟩ := h.eq_or_eq h'
    exacts [e.symm, e'.symm.trans e.symm]
  | @exceptional _ j a' b' y _ _ _ h' =>
    obtain rfl := (List.mem_pair.1 hxi).resolve_left (hne (by simp [Joins]))
    obtain rfl : w = [(a', some (R.brane i 1)), (b', some (R.brane j 1))] := by
      obtain e | e := List.mem_pair.1 hwi
      · exact CellItem.disc.inj e
      · simp [← e, Joins] at h
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h.eq_or_eq h' <;> simp

end Reading

/-- **The list of a surface** satisfies the conditions on lists of cells. -/
theorem Presents.isSurface (h : Presents S l) : l.IsSurface := by
  obtain ⟨R⟩ := h
  have h0 : IsEmpty (Fin α.numClosed) := by
    rw [S.numClosed_in_eq_zero]
    infer_instance
  have hs (s) := (R.labels (R.place_mem_hole s)).1 s rfl
  have ha (s) := R.after _ (S.special_not_closed s) (place S s).2
  have hm {x} (hx : x ∈ l) (h : x.ends = []) : x ≠ .disc [] ∧ ∀ c, x ≠ .annulus c [] := by
    obtain ⟨i, hi, hxi⟩ := R.exists_mem_items hx h
    exact ((R.describes i hi).of_mem hxi).2.2.2
  have he {x a b} (hx : x ∈ l) (h : Joins x a b) : l.labelAfter a = l.labelBefore b := by
    obtain ⟨i, hi, hxi⟩ | ⟨k, rfl⟩ := R.mem_edge hx h
    · exact (R.labels hi).2 x hxi a b h
    · have h1 := (hs (.inr (.inr (k, true)))).2 _ (((S.label_node k).and
        (ha (.inr (.inr (k, false))))).mono fun t h => h.1.2.trans h.2)
      have h2 := (hs (.inr (.inr (k, false)))).2 _ (((S.label_node k).and
        (ha (.inr (.inr (k, true))))).mono fun t h => h.1.1.trans h.2)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h.eq_or_eq (R.joins k)
      exacts [(hs _).1.trans h2.symm, (hs _).1.trans h1.symm]
  refine ⟨⟨R.nodup, R.ends_perm, R.annulus_perm, ?_, R.openIn_perm, R.openOut_perm,
    fun w hw e => (hm hw rfl).1 (e ▸ rfl), fun c w hw e => (hm hw rfl).2 c (e ▸ rfl),
    fun a b h => ⟨he h (.inl rfl), he h (.inr rfl)⟩, fun o a h => ?_, fun o a h => ?_,
    fun c => h0.elim c, fun a ha h => ?_, fun a ha => ?_⟩, R.isStable⟩
  · exact .of_eq (Subsingleton.elim _ _)
  · obtain rfl := R.eq_slot_openIn h
    exact ⟨(hs _).2 _ ((S.label_openIn o).mono fun t h => h.1),
      (hs _).1.trans (congrArg some ((ha _).unique ((S.label_openIn o).mono fun t h => h.2)))⟩
  · obtain rfl := R.eq_slot_openOut h
    exact ⟨(hs _).2 _ ((S.label_openOut o).mono fun t h => h.1),
      (hs _).1.trans (congrArg some ((ha _).unique ((S.label_openOut o).mono fun t h => h.2)))⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, hxi⟩ := R.exists_mem_items hx (by cases x <;> simp [CellItem.word] at hp <;> rfl)
    rw [CellList.labelAfter_eq R.nodup hx hp] at h
    exact absurd h (((R.describes i hi).of_mem hxi).2.2.1 p hp)
  · obtain ⟨c, -⟩ := CellList.mem_closedInSlots.1 ha
    exact h0.elim c

end FurtherNotions.SurfaceStrata
