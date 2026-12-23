/-
Connected cabling of the closure of a strand.
-/
import Canon.Published2.ChordCabling
import Canon.Lemmas.StrandChord.Closure
import Canon.Lemmas.StrandChord.LieWeight.Pull

/-!
# Connected cabling and strands

A chord diagram on one strand closes up to a chord diagram on a circle.  Its connected cabling is
obtained by replacing the strand by `p` parallel copies and closing these up to one circle, one
after the other.
-/

namespace Published2.ChordCabling

open ChordDiagram StrandChord

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The connected cabling of the diagram of a Gauss code is the sum over the lifts of this code. -/
theorem connectedCabling_of {k : ℕ} (i : Fin k) (p : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    connectedCabling R i p (Space.of R (OnCircles.mk w hw)) = coverSum R i p w := by
  have h : connectedCabling R i p (Space.of R (OnCircles.mk w hw))
      = (OnCircles.mk w hw).lift (coverSum R i p) := by
    show Finsupp.linearCombination R _ _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  rw [h, lift_coverSum_mk]

/-- The word of chords that are given by their ends on a line can be read off any list of the ends
in increasing order. -/
theorem ofWords_lineWord {K : Type*} [LinearOrder K] {κ : Fin m × Bool → K}
    (hκ : Function.Injective κ) {E : List (Fin m × Bool)} (hE : (E.map κ).Pairwise (· < ·))
    (hmem : ∀ x, x ∈ E) :
    Space.ofWords R (fun _ : Fin 1 =>
        lineWord (Finset.univ.image fun a => s(κ (a, false), κ (a, true))))
      = Space.ofWords R fun _ => E.map fun x => (x.1 : ℕ) := by
  set U : Finset (Sym2 (Fin m × Bool)) := Finset.univ.image fun a => s((a, false), (a, true)) with hU
  have hmemU : ∀ x a, x ∈ s(((a : Fin m), false), (a, true)) ↔ x.1 = a := fun x a => by
    obtain ⟨b, c⟩ := x
    cases c <;> simp
  have hUκ : (Finset.univ.image fun a => s(κ (a, false), κ (a, true))) = U.image (Sym2.map κ) := by
    rw [Finset.image_image]
    rfl
  have hpt : chordPoints U = Finset.univ := by
    ext x
    simp only [mem_chordPoints, Finset.mem_univ, iff_true]
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x.1), (hmemU x x.1).2 rfl⟩
  have hs : ((chordPoints U).image κ).sort (· ≤ ·) = E.map κ :=
    sort_eq_of_pairwise_lt hE fun z => by simp [hpt, hmem]
  rw [hUκ, lineWord_image_of_sort hκ.injOn (fun x _ => hpt ▸ Finset.mem_univ x) hs]
  have hat : ∀ x, chordsAt U x = {s((x.1, false), (x.1, true))} := fun x => by
    ext c
    rw [chordsAt, Finset.mem_filter, Finset.mem_singleton, hU, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, -, rfl⟩, h⟩
      rw [(hmemU x a).1 h]
    · rintro rfl
      exact ⟨⟨x.1, Finset.mem_univ _, rfl⟩, (hmemU x x.1).2 rfl⟩
  have hmap : E.map (chordsAt U)
      = (E.map Prod.fst).map fun a => ({s((a, false), (a, true))} : Finset (Sym2 _)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => hat x
  rw [hmap, firstPlaces_map _ _ fun a _ b _ h => ?_]
  · rcases isEmpty_or_nonempty (Fin m) with h | h
    · obtain rfl : E = [] := List.eq_nil_iff_forall_not_mem.2 fun x => isEmptyElim x.1
      rfl
    · rw [Space.ofWords_firstPlaces R _ Fin.val fun _ _ _ _ h => Fin.ext h, List.map_map]
      rfl
  · exact (hmemU (a, false) b).1 (Finset.singleton_injective h ▸ Sym2.mem_mk_left _ _)

/-- The points of a strand in the order in which its closure meets them. -/
theorem exists_list {e : Fin m × Bool → ℕ} (he : Function.Injective e) :
    ∃ E : List (Fin m × Bool), E.Pairwise (fun x y => e y < e x) ∧ ∀ x, x ∈ E := by
  have hp := List.perm_insertionSort (fun x y => e y ≤ e x) (Finset.univ : Finset (Fin m × Bool)).toList
  have : Std.Total fun x y : Fin m × Bool => e y ≤ e x := ⟨fun x y => le_total (e y) (e x)⟩
  have : IsTrans (Fin m × Bool) fun x y => e y ≤ e x := ⟨fun _ _ _ h h' => h'.trans h⟩
  refine ⟨_, ((List.pairwise_insertionSort (fun x y => e y ≤ e x) _).and
    (hp.nodup_iff.2 (Finset.nodup_toList _))).imp fun h => lt_of_le_of_ne h.1 fun h' =>
      h.2 (he h').symm, fun x => hp.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ x))⟩

/-- Every chord has two ends. -/
theorem isCode_ends {E : List (Fin m × Bool)} (hE : E.Nodup) (hmem : ∀ x, x ∈ E) :
    IsCode fun _ : Fin 1 => E.map fun x => (x.1 : ℕ) := by
  have h := isCode_map_of_count (W := E.map Prod.fst) Fin.val (fun _ _ _ _ h => Fin.ext h)
    fun a _ => ?_
  · rwa [List.map_map] at h
  · have h2 : (E.filter fun x => x.1 = a).Perm [(a, false), (a, true)] := by
      refine (List.perm_ext_iff_of_nodup (hE.filter _) (by simp)).2 fun x => ?_
      obtain ⟨b, c⟩ := x
      cases c <;> simp [hmem]
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    exact h2.length_eq

/-- The connected cabling of the closure of a strand is the closure of the strand replaced by `p`
parallel copies, which are run through one after the other. -/
theorem connectedCabling_closure (p : ℕ) (x : ChordAlgebra R (Fin 1)) :
    connectedCabling R 0 p (ChordAlgebra.closure R [0] x)
      = ChordAlgebra.closure R (List.finRange p)
        (ChordAlgebra.pull R (fun _ : Fin p => some (0 : Fin 1)) x) := by
  refine LinearMap.congr_fun (f := connectedCabling R 0 p ∘ₗ ChordAlgebra.closure R [0])
    (g := ChordAlgebra.closure R (List.finRange p) ∘ₗ
      (ChordAlgebra.pull R fun _ : Fin p => some (0 : Fin 1)).toLinearMap)
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_) x
  classical
  set m := Fintype.card D.chords
  set π : Fin m ≃ D.chords := (Fintype.equivFin _).symm
  set e : Fin m × Bool → Fin 1 × ℕ := fun x => Raw.setEnd D.chords (π x.1, x.2)
  have he : Function.Injective e := (Raw.setEnd_injective D.isValid_chords).comp fun x y h => by
    simpa [Prod.ext_iff] using h
  have hset : D.chords = Finset.univ.image fun a => s(e (a, false), e (a, true)) := by
    refine Finset.coe_injective ?_
    rw [← Raw.range_setEnd D.chords, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (π.surjective.range_comp fun a =>
      s(Raw.setEnd D.chords (a, false), Raw.setEnd D.chords (a, true))).symm
  have he2 : Function.Injective fun x => (e x).2 := fun x y h =>
    he (Prod.ext (Subsingleton.elim _ _) h)
  obtain ⟨E, hE, hmem⟩ := exists_list he2
  have hnodup : E.Nodup := hE.imp fun h h' => h.ne (congrArg (fun x => (e x).2) h'.symm)
  have h0 : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by simp [Subsingleton.elim s 0]
  have hp : ∀ s : Fin p, s ∈ List.finRange p := List.mem_finRange
  have h1 : ChordAlgebra.closure R [0] (ChordAlgebra.of R (Fin 1) D)
      = Space.ofWords R fun _ : Fin 1 => E.map fun x => (x.1 : ℕ) := by
    rw [ChordAlgebra.closure_of_eq_ofWords R h0, Diagram.closureWord, hset, Finset.image_image]
    refine ofWords_lineWord R ((walkKey_injective h0).comp he) (List.pairwise_map.2 ?_) hmem
    refine hE.imp fun {x y} h => ?_
    exact walkKey_lt_walkKey.2
      (Or.inr ⟨congrArg (List.idxOf · [0]) (Subsingleton.elim (e x).1 (e y).1), h⟩)
  have h2 : ∀ s : Fin m × Bool → Fin p,
      Space.ofWords R (fun _ : Fin 1 => (Diagram.ofRaw (Finset.univ.image fun a =>
          s((s (a, false), (e (a, false)).2), (s (a, true), (e (a, true)).2)))).closureWord
            (List.finRange p))
        = Space.ofWords R fun _ : Fin 1 =>
          (sheetWord (E.map fun x => (x, s x))).map fun x => (x.1 : ℕ) := fun s => by
    have hs : Function.Injective fun x => (s x, (e x).2) := fun x y h => he2 (Prod.mk.inj h).2
    rw [Diagram.closureWord_ofRaw hp (Raw.isValid_image_pair hs), Finset.image_image]
    refine ofWords_lineWord R ((walkKey_injective hp).comp hs) (List.pairwise_map.2 ?_) fun x => ?_
    · rw [sheetWord_map_mk, List.pairwise_flatMap]
      refine ⟨fun j _ => (hE.filter _).imp_of_mem fun {x y} hx hy h => walkKey_lt_walkKey.2
        (Or.inr ⟨?_, h⟩), List.pairwise_lt_range.imp fun {j j'} hj x hx y hy =>
          walkKey_lt_walkKey.2 (Or.inl ?_)⟩
      · have hx' : (s x : ℕ) = j := by simpa using (List.mem_filter.1 hx).2
        have hy' : (s y : ℕ) = j := by simpa using (List.mem_filter.1 hy).2
        simp only [List.idxOf_finRange, hx', hy']
      · have hx' : (s x : ℕ) = j := by simpa using (List.mem_filter.1 hx).2
        have hy' : (s y : ℕ) = j' := by simpa using (List.mem_filter.1 hy).2
        simpa only [List.idxOf_finRange, hx', hy'] using hj
    · have := (perm_sheetWord (E.map fun x => (x, s x))).mem_iff (a := x)
      rw [this, List.map_map]
      exact List.mem_map.2 ⟨x, hmem x, rfl⟩
  have h3 : (Fintype.piFinset fun x : Fin m × Bool =>
      Finset.univ.filter fun _ : Fin p => some (0 : Fin 1) = some (e x).1) = Finset.univ := by
    ext s
    simp [Subsingleton.elim (e _).1 0]
  have hc := isCode_ends hnodup hmem
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, Space.ofWords_of_isCode R hc,
    connectedCabling_of, coverSum_eq, liftSum_map, liftSum_of_nodup hnodup hmem]
  show _ = ChordAlgebra.closure R _ (ChordAlgebra.pull R _ (ChordAlgebra.of R (Fin 1) D))
  rw [ChordAlgebra.pull_of, Diagram.sum_map_lifts, map_sum]
  simp only [ChordAlgebra.closure_of_eq_ofWords R hp]
  rw [hset, Diagram.sum_rawLifts_image_pair _ he, h3]
  refine Finset.sum_congr rfl fun s _ => (Eq.trans (h2 s) ?_).symm
  rw [sheetWord_map]
  refine congrArg (Space.ofWords R) (funext fun c => ?_)
  rw [Subsingleton.elim c 0, Function.update_self]

end Published2.ChordCabling
