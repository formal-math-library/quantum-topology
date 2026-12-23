import Canon.Lemmas.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Jacobi.Forest.ChordPeel
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.RemoveChordConnSum

/-!
# Removing a chord from closed chord diagrams

On the closed diagram of a word the removal of a chord is the sum, over the letters, of the
words without this letter. An isolated chord that is removed leaves the word that the chord
itself would leave, so the removal kills the deframing of every chord diagram.

## Main results

* `Jacobi.TangleSpace.removeChord_of_chordTangle`: the removal on the diagram of a word.
* `Jacobi.removeChord_ofChordSpace_unframedSection`: the removal kills deframed diagrams.
* `Jacobi.removeChord_closed_mul`: it is a derivation of the algebra of closed diagrams.
-/

noncomputable section

namespace ChordDiagram

/-- Leaving out a letter commutes with making chords isolated. -/
theorem filter_ne_isolateAux (S seen : Finset ℕ) (l : List ℕ) (a : ℕ) :
    (isolateAux S seen l).filter (fun x => x ≠ a) =
      isolateAux S seen (l.filter fun x => x ≠ a) := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    rw [isolateAux_cons, List.filter_append, ih]
    by_cases hx : x = a
    · subst hx
      rw [List.filter_cons_of_neg (a := x) (l := l) (by simp)]
      have h0 : (if x ∈ S then (if x ∈ seen then [] else [x, x]) else [x]).filter
          (fun y => y ≠ x) = [] := by
        split_ifs <;> simp
      rw [h0, List.nil_append]
      refine isolateAux_congr (fun _ _ => Iff.rfl) fun y hy _ => ?_
      have hyx : y ≠ x := by simpa using (List.mem_filter.mp hy).2
      simp [hyx]
    · rw [List.filter_cons_of_pos (a := x) (l := l) (by simpa using hx), isolateAux_cons]
      congr 1
      split_ifs <;> simp [hx]

/-- Without the letter `a` a word with isolated chords does not see whether `a` is isolated. -/
theorem filter_ne_isolateAux_insert (S seen : Finset ℕ) (l : List ℕ) (a : ℕ) :
    (isolateAux (insert a S) seen l).filter (fun x => x ≠ a) =
      (isolateAux S seen l).filter (fun x => x ≠ a) := by
  rw [filter_ne_isolateAux, filter_ne_isolateAux]
  refine isolateAux_congr (fun y hy => ?_) fun _ _ _ => Iff.rfl
  have hya : y ≠ a := by simpa using (List.mem_filter.mp hy).2
  simp [hya]

end ChordDiagram

namespace Jacobi

open TangleDiagram TangleSpace

variable {k : Type*} [CommRing k]

/-- The circle is no circled star. -/
theorem circle_ne_circledAsterisk : ∀ _ : Unit, SiteKind.circle ≠ SiteKind.circledAsterisk :=
  fun _ h => nomatch h

/-- Leaving out a letter keeps the condition that every letter occurs twice. -/
theorem count_filter_ne_eq_two {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2) (a : ℕ) :
    ∀ x ∈ v.filter (fun x => x ≠ a), (v.filter fun x => x ≠ a).count x = 2 := fun x hx => by
  rw [List.count_filter (p := fun x => decide (x ≠ a)) (List.mem_filter.mp hx).2]
  exact h x (List.mem_filter.mp hx).1

namespace TangleSpace

variable {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2)

/-- The colouring of the legs of the diagram of a word that singles out one letter. -/
def letterColouring (a : ℕ) : (chordTangle v h).V ⊕ (chordTangle v h).L → Fin 2 :=
  Sum.elim (fun _ => 1) fun i : Fin v.length => if v.get i = a then 0 else 1

/-- Separating a letter colours whole components. -/
theorem isNodeColoring_letterColouring (a : ℕ) :
    (chordTangle v h).IsNodeColoring (letterColouring h a) := by
  rintro (⟨x, _⟩ | i)
  · exact Fin.elim0 x
  · change (if v.get (chordPartner v i) = a then (0 : Fin 2) else 1) = if v.get i = a then 0 else 1
    rw [((chordPartner_spec h i _).mp rfl).2]

/-- An end is separated exactly when it carries the letter. -/
theorem letterColouring_eq_zero_iff (a : ℕ) (i : Fin v.length) :
    letterColouring h a (Sum.inr i) = 0 ↔ v.get i = a := by
  change (if v.get i = a then (0 : Fin 2) else 1) = 0 ↔ _
  by_cases e : v.get i = a
  · exact iff_of_true (if_pos e) e
  · exact iff_of_false (fun h' => absurd ((if_neg e).symm.trans h') (by decide)) e

/-- The chord functional on a part of the diagram of a word. -/
theorem chordCount_part_chordTangle (c : (chordTangle v h).V ⊕ (chordTangle v h).L → Fin 2)
    (hc : (chordTangle v h).IsNodeColoring c) :
    chordCount k (fun _ : Unit => SiteKind.circle) () ()
        (of k _ ((chordTangle v h).part c hc 0)) =
      if (Finset.univ.filter fun i : Fin v.length => c (Sum.inr i) = 0).card = 2 then 1 else 0 := by
  rw [chordCount_of]
  refine if_congr ?_ rfl rfl
  have hV : Fintype.card ((chordTangle v h).part c hc 0).V = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => Fin.elim0 x.1⟩
  have hL : ((chordTangle v h).part c hc 0).numLegs () =
      (Finset.univ.filter fun i : Fin v.length => c (Sum.inr i) = 0).card := by
    have e := sum_numLegs_eq_card ((chordTangle v h).part c hc 0)
    rw [Finset.univ_unique, Finset.sum_singleton] at e
    exact e.trans (Fintype.card_subtype _)
  rw [and_iff_right hV]
  constructor
  · intro e
    rw [← hL, e]
    rfl
  · intro e
    funext u
    cases u
    rw [hL, e]
    rfl

/-- The part off one letter of the diagram of a word is the diagram of the word without it. -/
theorem of_part_letterColouring (a : ℕ) :
    of k (fun _ : Unit => SiteKind.circle)
        ((chordTangle v h).part (letterColouring h a) (isNodeColoring_letterColouring h a) 1) =
      of k _ (chordTangle _ (count_filter_ne_eq_two h a)) := by
  have h1 : ∀ i : Fin v.length, letterColouring h a (Sum.inr i) = 1 ↔ v.get i ≠ a := fun i => by
    change (if v.get i = a then (0 : Fin 2) else 1) = 1 ↔ _
    by_cases e : v.get i = a
    · exact iff_of_false (fun h' => absurd ((if_pos e).symm.trans h') (by decide)) (not_not.mpr e)
    · exact iff_of_true (if_neg e) e
  let L := {i : Fin v.length // letterColouring h a (Sum.inr i) = 1}
  let τ : L → L := fun i => ⟨chordPartner v i.1, by
    rw [h1, ((chordPartner_spec h i.1 _).mp rfl).2]
    exact (h1 _).mp i.2⟩
  have hτ : Function.Involutive τ := fun i => Subtype.ext (chordPartner_involutive h i.1)
  have hτ' : ∀ i, τ i ≠ i := fun i e => chordPartner_ne h i.1 (congrArg Subtype.val e)
  let ls : List L := (List.finRange v.length).filterMap fun i =>
    if hi : letterColouring h a (Sum.inr i) = 1 then some ⟨i, hi⟩ else none
  have hls : ls.map (fun i => v.get i.1) = v.filter fun x => x ≠ a := by
    have e : ls.map Subtype.val =
        (List.finRange v.length).filter fun i => letterColouring h a (Sum.inr i) = 1 :=
      map_val_filterMap_dite _ _
    calc ls.map (fun i => v.get i.1) = (ls.map Subtype.val).map v.get := (List.map_map ..).symm
      _ = ((List.finRange v.length).filter fun i => v.get i ≠ a).map v.get := by
        rw [e]
        exact congrArg _ (List.filter_congr fun i _ => decide_eq_decide.mpr (h1 i))
      _ = v.filter fun x => x ≠ a := by
        conv_rhs => rw [← List.map_get_finRange v, List.filter_map]
        rfl
  have hv : ∀ x ∈ ls.map (fun i : L => v.get i.1), (ls.map fun i : L => v.get i.1).count x = 2 := by
    rw [hls]
    exact count_filter_ne_eq_two h a
  have hnd : ls.Nodup := ((chordTangle v h).part (letterColouring h a)
    (isNodeColoring_letterColouring h a) 1).legs_nodup ()
  have hmem : ∀ x, x ∈ ls := fun x => by
    obtain ⟨u, hu⟩ := ((chordTangle v h).part (letterColouring h a)
      (isNodeColoring_letterColouring h a) 1).legs_cover x
    cases u
    exact hu
  have hiso : Iso (fun _ : Unit => SiteKind.circle)
      ((chordTangle v h).part (letterColouring h a) (isNodeColoring_letterColouring h a) 1)
      (pairingTangle τ hτ hτ' ls hnd hmem) := by
    have : IsEmpty ((chordTangle v h).part (letterColouring h a)
        (isNodeColoring_letterColouring h a) 1).V := ⟨fun x => Fin.elim0 x.1⟩
    refine Iso.of_pair
      (D := (chordTangle v h).part (letterColouring h a) (isNodeColoring_letterColouring h a) 1)
      (E := pairingTangle τ hτ hτ' ls hnd hmem) (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.refl L)
      ?_ fun _ => SiteKind.SameLegs.of_eq _ (List.map_id _).symm
    rintro (⟨x, _⟩ | (i : L))
    · exact Fin.elim0 x.1
    · have e : ((chordTangle v h).part (letterColouring h a)
          (isNodeColoring_letterColouring h a) 1).graph.pair (Sum.inr i) = Sum.inr (τ i) := by
        apply (chordTangle v h).partIncl_injective fun b => letterColouring h a b = 1
        exact (chordTangle v h).partIncl_restrictGraph_pair _
          ((isNodeColoring_letterColouring h a).isPart 1) (Sum.inr i)
      rw [e]
      rfl
  rw [← of_iso hiso, ← of_iso (pairingTangle_iso_chordTangle hτ hτ' ls hnd hmem
    (fun i : L => v.get i.1) (fun i => ((chordPartner_spec h i.1 _).mp rfl).2) hv)]
  exact congrArg _ (chordTangle_eq_of_eq hls _ _)

/-- **The removal of a chord from the diagram of a word.** -/
theorem removeChord_of_chordTangle :
    removeChord circle_ne_circledAsterisk () () (of k _ (chordTangle v h)) =
      ∑ a ∈ v.toFinset, of k (fun _ : Unit => SiteKind.circle)
        (chordTangle _ (count_filter_ne_eq_two h a)) := by
  classical
  rw [removeChord_of, splitSum]
  have hinj : Set.InjOn (letterColouring h) v.toFinset := fun a ha b _ e => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
    have := (letterColouring_eq_zero_iff h a i).mpr hi
    rw [e, letterColouring_eq_zero_iff] at this
    exact hi.symm.trans this
  refine ((Finset.sum_subset (Finset.subset_univ (v.toFinset.image (letterColouring h)))
    fun c _ hc => ?_).symm.trans (Finset.sum_image hinj)).trans
      (Finset.sum_congr rfl fun a ha => ?_)
  · by_cases hn : (chordTangle v h).IsNodeColoring c
    · rw [dif_pos hn, LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_part_chordTangle,
        if_neg, zero_smul]
      intro hcard
      obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hcard
      have hi : c (Sum.inr i) = 0 := by
        have := hset.symm ▸ Finset.mem_insert_self i {j}
        exact (Finset.mem_filter.mp this).2
      have hp : c (Sum.inr (chordPartner v i)) = 0 := (hn (Sum.inr i)).trans hi
      have hpj : chordPartner v i = j := by
        have : chordPartner v i ∈ ({i, j} : Finset (Fin v.length)) :=
          hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rcases Finset.mem_insert.mp this with e | e
        · exact absurd e (chordPartner_ne h i)
        · exact Finset.mem_singleton.mp e
      refine hc (Finset.mem_image.mpr
        ⟨v.get i, List.mem_toFinset.mpr (List.get_mem v i), funext fun x => ?_⟩)
      rcases x with x | l
      · exact Fin.elim0 x
      have hl : c (Sum.inr l) = 0 ↔ v.get l = v.get i := by
        constructor
        · intro e
          have : l ∈ ({i, j} : Finset (Fin v.length)) :=
            hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩
          rcases Finset.mem_insert.mp this with e' | e'
          · rw [e']
          · rw [Finset.mem_singleton.mp e', ← hpj, ((chordPartner_spec h i _).mp rfl).2]
        · intro e
          by_cases hli : l = i
          · rw [hli, hi]
          · rw [← (chordPartner_spec h i l).mpr ⟨hli, e⟩, hp]
      have key : ∀ x y : Fin 2, (x = 0 ↔ y = 0) → x = y := by decide
      exact key _ _ ((letterColouring_eq_zero_iff h _ l).trans hl.symm)
    · rw [dif_neg hn]
  · rw [dif_pos (isNodeColoring_letterColouring h a), LinearMap.comp_apply, LinearMap.lsmul_apply,
      chordCount_part_chordTangle, if_pos, one_smul, of_part_letterColouring]
    have hset : (Finset.univ.filter fun i : Fin v.length =>
        letterColouring h a (Sum.inr i) = 0) =
        Finset.univ.filter fun i : Fin v.length => v.get i = a :=
      Finset.filter_congr fun i _ => letterColouring_eq_zero_iff h a i
    rw [hset]
    exact (ChordDiagram.card_filter_getElem_eq_count v a).trans (h a (List.mem_toFinset.mp ha))

end TangleSpace

open ChordDiagram in
/-- **The removal of a chord kills the deframing of a chord diagram on a circle.** -/
theorem removeChord_ofChordSpace_unframedSection (y : ReducedSpace k 1) :
    removeChord circle_ne_circledAsterisk () () (ofChordSpace k (unframedSection k 1 y)) = 0 := by
  refine LinearMap.congr_fun (f := (removeChord circle_ne_circledAsterisk () ()).comp
    ((ofChordSpace k).comp (unframedSection k 1))) (g := 0) (ReducedSpace.hom_ext fun D => ?_) y
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, LinearMap.comp_apply, unframedSection_of, OnCircles.isolateSum_mk,
    LinearMap.zero_apply]
  simp only [map_sum, map_smul]
  let G : List ℕ → ClosedSpace k := fun u =>
    if h : ∀ x ∈ u, u.count x = 2 then TangleSpace.of k _ (chordTangle u h) else 0
  have hG : ∀ (u : List ℕ) (h : ∀ x ∈ u, u.count x = 2),
      TangleSpace.of k _ (chordTangle u h) = G u := fun u h => by simp only [G, dif_pos h]
  let F : Finset ℕ → ℕ → ClosedSpace k := fun S a => G ((isolate w S 0).filter fun x => x ≠ a)
  have hterm : ∀ S ∈ (selfLetters w).powerset,
      removeChord circle_ne_circledAsterisk () () (ofChordSpace k (Space.ofWords k (isolate w S))) =
        ∑ a ∈ selfLetters w, F S a := fun S hS => by
    have hS' := Finset.mem_powerset.mp hS
    have hc := hw.isolate hS'
    rw [Space.ofWords_of_isCode k hc, ofChordSpace_of_mk, removeChord_of_chordTangle]
    refine Finset.sum_congr ?_ fun a _ => hG _ _
    rw [selfLetters_one hw]
    ext a
    simp only [List.mem_toFinset, ← List.count_pos_iff]
    rw [count_isolate (fun x hx c hc' =>
      count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS' hx) hc') 0 a]
  rw [Finset.sum_congr rfl fun S hS => congrArg ((-1 : k) ^ S.card • ·) (hterm S hS)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSa : a ∉ S := fun h => Finset.notMem_erase a _ (Finset.mem_powerset.mp hS h)
  have hF : F (insert a S) a = F S a :=
    congrArg G (filter_ne_isolateAux_insert S ∅ (w 0) a)
  rw [hF, Finset.card_insert_of_notMem hSa, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]

/-- The removal of a chord is a derivation of the algebra of closed diagrams. -/
theorem removeChord_closed_mul [Invertible (2 : k)] (x y : ClosedSpace k) :
    removeChord circle_ne_circledAsterisk () () (x * y) =
      removeChord circle_ne_circledAsterisk () () x * y +
        x * removeChord circle_ne_circledAsterisk () () y := by
  have h := removeChord_connSum circle_ne_circledAsterisk circle_ne_circledAsterisk ()
    (Or.inr rfl) () () x y
  rw [if_pos ⟨rfl, rfl⟩, one_smul] at h
  exact h

end Jacobi
