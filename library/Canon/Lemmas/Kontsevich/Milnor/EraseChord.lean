import Canon.Lemmas.Kontsevich.Milnor.DeframedChords
import Mathlib.Data.Fin.SuccPred

/-!
# Removing a chord between two strands from the deframing of a chord diagram

A chord between two different strands is never made isolated, so removing it commutes with the
deframing: the removal of a chord from `a` to `b ≠ a` takes the deframing of a chord diagram to
the sum, over its chords between these strands, of the deframings of the diagrams without this
chord.

## Main definitions and results

* `Kontsevich.stringLinkIntegral.eraseChord`: the feet of a chord diagram without one chord.
* `Kontsevich.stringLinkIntegral.JoinsStrands`: a chord has its feet on the two given strands.
* `Kontsevich.stringLinkIntegral.removeChord_deframed_of_ne`: the removal on a deframing.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleDiagram TangleSpace

variable {m d : ℕ}

/-- The foot among `d + 1` chords of a foot among the `d` chords other than the chord `j`. -/
def liftFoot (j : Fin (d + 1)) : Fin d × Bool ↪ Fin (d + 1) × Bool :=
  j.succAboveEmb.prodMap (Function.Embedding.refl Bool)

/-- A foot is lifted by skipping the index `j`. -/
theorem liftFoot_apply (j : Fin (d + 1)) (g : Fin d × Bool) :
    liftFoot j g = (j.succAbove g.1, g.2) := rfl

/-- The feet of a chord diagram without the chord `j`, the other chords numbered in their
order. -/
def eraseChord (W : Fin m → List (Fin (d + 1) × Bool)) (j : Fin (d + 1)) :
    Fin m → List (Fin d × Bool) :=
  fun i => (W i).filterMap fun f => (finSuccEquiv' j f.1).map fun x => (x, f.2)

/-- The chord `j` has its feet on the strands `a` and `b`, in one of the two orders. -/
def JoinsStrands (W : Fin m → List (Fin d × Bool)) (a b : Fin m) (j : Fin d) : Prop :=
  ((j, false) ∈ W a ∧ (j, true) ∈ W b) ∨ ((j, false) ∈ W b ∧ (j, true) ∈ W a)

instance (W : Fin m → List (Fin d × Bool)) (a b : Fin m) (j : Fin d) :
    Decidable (JoinsStrands W a b j) := by
  unfold JoinsStrands
  infer_instance

/-- The feet left when a chord is erased are the other feet, in their order. -/
theorem map_liftFoot_eraseChord (W : Fin m → List (Fin (d + 1) × Bool)) (j : Fin (d + 1))
    (i : Fin m) : (eraseChord W j i).map (liftFoot j) = (W i).filter fun f => f.1 ≠ j := by
  unfold eraseChord
  induction W i with
  | nil => rfl
  | cons f l ih =>
    obtain ⟨x, s⟩ := f
    cases x using Fin.succAboveCases j with
    | x => simpa [finSuccEquiv'_at] using ih
    | p y => simpa [finSuccEquiv'_succAbove, Fin.succAbove_ne, liftFoot_apply] using ih

/-- Two lists of feet are equal if they agree as feet among one more chord. -/
theorem eq_of_map_liftFoot (j : Fin (d + 1)) {l l' : List (Fin d × Bool)}
    (h : l.map (liftFoot j) = l'.map (liftFoot j)) : l = l' :=
  List.map_injective_iff.mpr (liftFoot j).injective h

/-- A foot is on strand `i` after erasing exactly when its lift was there. -/
theorem mem_eraseChord_iff {W : Fin m → List (Fin (d + 1) × Bool)} {j : Fin (d + 1)} {i : Fin m}
    {g : Fin d × Bool} : g ∈ eraseChord W j i ↔ liftFoot j g ∈ W i := by
  rw [← List.mem_map_of_injective (liftFoot j).injective, map_liftFoot_eraseChord,
    List.mem_filter, and_iff_left_iff_imp]
  exact fun _ => decide_eq_true (Fin.succAbove_ne j g.1)

/-- Erasing a chord of a code of feet gives a code of feet. -/
theorem isFeetCode_eraseChord {W : Fin m → List (Fin (d + 1) × Bool)} (hW : IsFeetCode W)
    (j : Fin (d + 1)) : IsFeetCode (eraseChord W j) :=
  ⟨fun i => List.Nodup.of_map (liftFoot j)
      ((map_liftFoot_eraseChord W j i).symm ▸ (hW.1 i).filter _),
    fun i i' h _ hf hf' => hW.2.1 i i' h (mem_eraseChord_iff.mp hf) (mem_eraseChord_iff.mp hf'),
    fun g => (hW.2.2 (liftFoot j g)).imp fun _ => mem_eraseChord_iff.mpr⟩

/-- A chord is a self-chord after the erasure exactly if it is one before. -/
theorem mem_selfChords_eraseChord_iff {W : Fin m → List (Fin (d + 1) × Bool)} {j : Fin (d + 1)}
    {x : Fin d} : x ∈ selfChords (eraseChord W j) ↔ j.succAbove x ∈ selfChords W := by
  simp [selfChords, mem_eraseChord_iff, liftFoot_apply]

/-- A chord between two different strands is no self-chord. -/
theorem JoinsStrands.notMem_selfChords {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {a b : Fin m} (hab : a ≠ b) {j : Fin d} (h : JoinsStrands W a b j) : j ∉ selfChords W := by
  intro hj
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hW.2.1 a b hab (mem_of_mem_selfChords hW hj h1 true) h2
  · exact hW.2.1 a b hab (mem_of_mem_selfChords hW hj h2 false) h1

/-- The part off the chord `j` is the diagram without this chord. -/
theorem of_part_eq_ofFeet_eraseChord {W : Fin m → List (Fin (d + 1) × Bool)} (hW : IsFeetCode W)
    (j : Fin (d + 1)) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
        ((feetDiagram W hW).part (chordColouring W hW {j})
          (isNodeColoring_chordColouring W hW {j}) 1) = ofFeet (eraseChord W j) := by
  rw [ofFeet, dif_pos (isFeetCode_eraseChord hW j)]
  let E := (feetDiagram W hW).part (chordColouring W hW {j})
    (isNodeColoring_chordColouring W hW {j}) 1
  have hone : ∀ g, chordColouring W hW {j} (Sum.inr (liftFoot j g)) = 1 := fun g =>
    (chordColouring_eq_one_iff W hW {j} _ _).mpr
      (Finset.notMem_singleton.mpr (Fin.succAbove_ne j g.1))
  let e : (feetDiagram (eraseChord W j) (isFeetCode_eraseChord hW j)).L ≃ E.L :=
    Equiv.ofBijective (fun g => ⟨liftFoot j g, hone g⟩)
      ⟨fun g g' h => (liftFoot j).injective (congrArg Subtype.val h), fun f => by
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (fun h =>
          (chordColouring_eq_one_iff W hW {j} _ _).mp f.2 (Finset.mem_singleton.mpr h))
        exact ⟨(y, f.1.2), Subtype.ext (Prod.ext hy rfl)⟩⟩
  have : IsEmpty (feetDiagram (eraseChord W j) (isFeetCode_eraseChord hW j)).V := Fin.isEmpty
  have : IsEmpty E.V := ⟨fun v => Fin.elim0 v.1⟩
  refine of_iso (D := feetDiagram (eraseChord W j) (isFeetCode_eraseChord hW j)) (E := E)
    (Iso.of_pair (Equiv.equivOfIsEmpty _ _) e ?_ fun s => SiteKind.SameLegs.of_eq _ ?_)
  · rintro (⟨v, _⟩ | g)
    · exact Fin.elim0 v
    · apply (feetDiagram W hW).partIncl_injective fun a => chordColouring W hW {j} a = 1
      exact (feetDiagram W hW).partIncl_restrictGraph_pair _
        ((isNodeColoring_chordColouring W hW {j}).isPart 1) (Sum.inr (e g))
  · apply List.map_injective_iff.mpr Subtype.val_injective
    refine (map_val_filterMap_dite _ _).trans ?_
    refine Eq.trans ?_ (List.map_map ..).symm
    refine Eq.trans ?_ (map_liftFoot_eraseChord W j s).symm
    exact List.filter_congr fun f _ => decide_eq_decide.mpr
      ((chordColouring_eq_one_iff W hW {j} f.1 f.2).trans (by simp))

/-- Erasing a chord commutes with making other chords isolated. -/
theorem eraseChord_isolated (W : Fin m → List (Fin (d + 1) × Bool)) (j : Fin (d + 1))
    (S : Finset (Fin d)) :
    eraseChord (isolated W (S.map j.succAboveEmb)) j = isolated (eraseChord W j) S := by
  funext i
  apply eq_of_map_liftFoot j
  rw [map_liftFoot_eraseChord]
  unfold isolated
  have hj : j ∉ S.map j.succAboveEmb := fun h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact Fin.succAbove_ne j y hy
  have key := map_liftFoot_eraseChord W j i
  revert key
  generalize eraseChord W j i = l'
  intro key
  rw [List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_eq_self.mpr fun f hf => by
      obtain ⟨f0, hf0, hff⟩ := List.mem_flatMap.mp hf
      have h0 : f0.1 ∈ S.map j.succAboveEmb := (of_decide_eq_true (List.mem_filter.mp hf0).2).1
      rcases List.mem_cons.mp hff with rfl | hff
      · exact decide_eq_true fun e : f.1 = j => hj (e ▸ h0)
      · rw [List.mem_singleton.mp hff]
        exact decide_eq_true fun e : f0.1 = j => hj (e ▸ h0)]
    have e1 : (W i).filter (fun f => f.1 ∈ S.map j.succAboveEmb ∧ f.2 = false) =
        (l'.map (liftFoot j)).filter fun f => f.1 ∈ S.map j.succAboveEmb ∧ f.2 = false := by
      rw [key, List.filter_filter]
      refine List.filter_congr fun f _ => ?_
      by_cases e : f.1 = j <;> simp [e, hj]
    rw [e1, List.filter_map, List.flatMap_map, List.map_flatMap]
    simp [Function.comp_def, liftFoot_apply]
  · rw [List.filter_filter]
    have e2 : (W i).filter (fun f => decide (f.1 ≠ j) && decide (f.1 ∉ S.map j.succAboveEmb)) =
        (l'.map (liftFoot j)).filter fun f => f.1 ∉ S.map j.succAboveEmb := by
      rw [key, List.filter_filter]
      exact List.filter_congr fun f _ => Bool.and_comm ..
    rw [e2, List.filter_map]
    simp [Function.comp_def, liftFoot_apply]

/-- The functional of a chord from `a` to `b ≠ a` on the part of a set of chords of a diagram. -/
theorem chordCount_part_chordColouring {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {a b : Fin m} (hab : a ≠ b) (J : Finset (Fin d)) :
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (TangleSpace.of ℂ _
        ((feetDiagram W hW).part (chordColouring W hW J)
          (isNodeColoring_chordColouring W hW J) 0)) =
      if ∃ j, J = {j} ∧ JoinsStrands W a b j then 1 else 0 := by
  classical
  rw [chordCount_of]
  refine if_congr ?_ rfl rfl
  have hV : Fintype.card ((feetDiagram W hW).part (chordColouring W hW J)
      (isNodeColoring_chordColouring W hW J) 0).V = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun v => Fin.elim0 v.1⟩
  rw [and_iff_right hV]
  have hlen : ∀ s, ((feetDiagram W hW).part (chordColouring W hW J)
      (isNodeColoring_chordColouring W hW J) 0).numLegs s =
      ((W s).toFinset.filter fun f => f.1 ∈ J).card := fun s => by
    have h := congrArg List.length
      (map_val_filterMap_dite (fun f : Fin d × Bool => chordColouring W hW J (Sum.inr f) = 0)
        (W s))
    rw [List.length_map] at h
    refine h.trans ?_
    refine (congrArg List.length (List.filter_congr (q := fun f : Fin d × Bool => decide (f.1 ∈ J))
      fun f _ => decide_eq_decide.mpr (chordColouring_eq_zero_iff W hW J f.1 f.2))).trans ?_
    rw [← List.toFinset_card_of_nodup ((hW.1 s).filter _), List.toFinset_filter]
    simp
  constructor
  · intro h
    have h2 := sum_numLegs_eq_card ((feetDiagram W hW).part (chordColouring W hW J)
      (isNodeColoring_chordColouring W hW J) 0)
    rw [h, sum_chordFeet] at h2
    have hcard : Fintype.card ((feetDiagram W hW).part (chordColouring W hW J)
        (isNodeColoring_chordColouring W hW J) 0).L = (J ×ˢ (Finset.univ : Finset Bool)).card :=
      Fintype.card_of_subtype (J ×ˢ (Finset.univ : Finset Bool)) fun x => by
        rw [Finset.mem_product]
        exact (and_iff_left (Finset.mem_univ _)).trans
          (chordColouring_eq_zero_iff W hW J x.1 x.2).symm
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool] at h2
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by omega)
    refine ⟨j, rfl, ?_⟩
    have hat : ∀ s, (s = a ∨ s = b) → ∃ x, (j, x) ∈ W s := fun s hs => by
      have hpos : 0 < ((W s).toFinset.filter fun f : Fin d × Bool => f.1 ∈ ({j} : Finset _)).card :=
        by rw [← hlen, h]; rcases hs with rfl | rfl <;> simp [chordFeet]
      obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton] at hxy
      exact ⟨y, hxy.2 ▸ hxy.1⟩
    obtain ⟨x, hx⟩ := hat a (Or.inl rfl)
    obtain ⟨y, hy⟩ := hat b (Or.inr rfl)
    cases x <;> cases y
    · exact absurd hy (hW.2.1 a b hab hx)
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact absurd hy (hW.2.1 a b hab hx)
  · rintro ⟨j, rfl, hj⟩
    obtain ⟨u, hu⟩ : ∃ u, (j, u) ∈ W a ∧ (j, !u) ∈ W b := by
      rcases hj with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h.2, h.1⟩
    funext s
    rw [hlen]
    have hset : ((W s).toFinset.filter fun f : Fin d × Bool => f.1 ∈ ({j} : Finset _)) =
        if s = a then {(j, u)} else if s = b then {(j, !u)} else ∅ := by
      have huniq : ∀ (x : Bool) (t t' : Fin m), (j, x) ∈ W t → (j, x) ∈ W t' → t = t' :=
        fun x t t' ht ht' => by_contra fun hne => hW.2.1 t t' hne ht ht'
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hmem, rfl⟩
        by_cases hy : y = u
        · subst hy
          rw [if_pos (huniq y s a hmem hu.1)]
          exact Finset.mem_singleton_self _
        · obtain rfl : y = !u := by cases y <;> cases u <;> simp_all
          have hsb := huniq _ s b hmem hu.2
          rw [if_neg (hsb ▸ hab.symm), if_pos hsb]
          exact Finset.mem_singleton_self _
      · split_ifs with h1 h2
        · intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
          exact ⟨h1 ▸ hu.1, rfl⟩
        · intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
          exact ⟨h2 ▸ hu.2, rfl⟩
        · simp
    rw [hset]
    by_cases h1 : s = a
    · subst h1
      simp [chordFeet, hab]
    · by_cases h2 : s = b
      · subst h2
        simp [chordFeet, hab.symm]
      · simp [chordFeet, h1, h2]

/-- **Removing a chord between two strands from the deframing of a chord diagram.** -/
theorem removeChord_deframed_of_ne {W : Fin m → List (Fin (d + 1) × Bool)} (hW : IsFeetCode W)
    {a b : Fin m} (hab : a ≠ b) :
    removeChord (intervals_ne_circledAsterisk m) a b (deframed W) =
      ∑ j, if JoinsStrands W a b j then deframed (eraseChord W j) else 0 := by
  classical
  have hterm : ∀ S ∈ (selfChords W).powerset,
      removeChord (intervals_ne_circledAsterisk m) a b (ofFeet (isolated W S)) =
        ∑ j, if JoinsStrands W a b j then ofFeet (eraseChord (isolated W S) j) else 0 := by
    intro S hS
    have hS' := Finset.mem_powerset.mp hS
    have hWS := isFeetCode_isolated hW hS'
    rw [removeChord_ofFeet hWS, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map ⟨fun j : Fin (d + 1) => ({j} : Finset _), Finset.singleton_injective⟩))
      fun J _ hJ => ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [chordCount_part_chordColouring hWS hab, of_part_eq_ofFeet_eraseChord hWS j]
      have hiff : (∃ i, ({j} : Finset (Fin (d + 1))) = {i} ∧
          JoinsStrands (isolated W S) a b i) ↔ JoinsStrands W a b j := by
        constructor
        · rintro ⟨i, hi, h⟩
          rw [← Finset.singleton_inj.mp hi] at h
          simpa [JoinsStrands, mem_isolated_iff hW hS'] using h
        · exact fun h => ⟨j, rfl, by simpa [JoinsStrands, mem_isolated_iff hW hS'] using h⟩
      rw [if_congr hiff rfl rfl, ite_smul, one_smul, zero_smul]
    · rw [chordCount_part_chordColouring hWS hab, if_neg, zero_smul]
      rintro ⟨i, rfl, -⟩
      exact hJ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
  unfold deframed
  simp only [map_sum, map_smul]
  rw [Finset.sum_congr rfl fun S hS => congrArg ((-1 : ℂ) ^ S.card • ·) (hterm S hS)]
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : JoinsStrands W a b j
  · simp only [if_pos hj]
    have hset : selfChords W = (selfChords (eraseChord W j)).map j.succAboveEmb := by
      ext x
      cases x using Fin.succAboveCases j with
      | x =>
        refine iff_of_false (hj.notMem_selfChords hW hab) fun h => ?_
        obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
        exact Fin.succAbove_ne j y hy
      | p y => exact mem_selfChords_eraseChord_iff.symm.trans (Finset.mem_map' _).symm
    rw [hset]
    have hpow : ((selfChords (eraseChord W j)).map j.succAboveEmb).powerset =
        (selfChords (eraseChord W j)).powerset.map
          ⟨Finset.map j.succAboveEmb, Finset.map_injective _⟩ := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        obtain ⟨S', hS', rfl⟩ := Finset.subset_map_iff.mp h
        exact ⟨S', hS', rfl⟩
      · rintro ⟨S', hS', rfl⟩
        exact Finset.map_subset_map.mpr hS'
    rw [hpow, Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.card_map, eraseChord_isolated]
  · simp only [if_neg hj, Finset.sum_const_zero]

end stringLinkIntegral

end Kontsevich
