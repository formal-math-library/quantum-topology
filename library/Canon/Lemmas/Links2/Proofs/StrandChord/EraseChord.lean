import Canon.Lemmas.Kontsevich.Milnor.EraseChord
import Canon.Lemmas.Links2.Proofs.StrandChord.Words
import Canon.Published2.StrandChordDeletion

/-!
# Deleting a chord between two strands

The proofs on string links number the chords of a chord diagram on strands and list the two feet
`(j, false)` and `(j, true)` of every chord `j` along the strands.  The numbers of the feet are
words, whose official diagram has a chord between the places of the two feet of every number.  Under
this identification a chord joins two strands, and is deleted, in the proofs as it is officially.

## Main results

* `Published2.Links.StrandWords.existsUnique_foot`: every foot has one place.
* `Published2.Links.StrandWords.joinsStrands_iff`: a chord joins two strands.
* `Published2.Links.StrandWords.deleteChord_ofWords_feet`: the deletion of a chord.
-/

open Kontsevich.stringLinkIntegral StrandChord StrandChord.Diagram

namespace Published2.Links.StrandWords

section Words

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α]

/-- Deleting the chord with the letter `a` from the diagram of a family of words leaves the diagram
of the words without this letter. -/
theorem deleteChord_ofWords {w : ι → List α} (hw : ∀ a, ∑ s, (w s).count a = 2) {a : α}
    {x y : ι × ℕ} (hxy : x ≠ y) (hx : (w x.1)[x.2]? = some a) (hy : (w y.1)[y.2]? = some a) :
    StrandChordDeletion.deleteChord (ofWords w) s(x, y) =
      ofWords fun s => (w s).filter fun b => b ≠ a := by
  let L : ι → List (ℕ × α) := fun s => (places w s).filter fun p => p.2 ≠ a
  have hL : Increasing L := fun s =>
    (increasing_places w s).sublist (List.filter_sublist.map _)
  have hs (s : ι) : (L s).map Prod.snd = (w s).filter fun b => b ≠ a := by
    conv_rhs => rw [← map_snd_places w s, List.filter_map]
    rfl
  have hp := isPaired_places hw
  have hx' : (x, a) ∈ marks (places w) := mem_marks.2 (mem_places.2 hx)
  have hy' : (y, a) ∈ marks (places w) := mem_marks.2 (mem_places.2 hy)
  have hm {u : ι × ℕ} {b : α} : (u, b) ∈ marks L ↔ (u, b) ∈ marks (places w) ∧ b ≠ a := by
    simp [mem_marks, L]
  have h1 : (joined (marks (places w))).erase s(x, y) = joined (marks L) := by
    ext c
    induction c using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_erase, mk_mem_joined, mk_mem_joined]
      simp only [hm]
      constructor
      · rintro ⟨hne, huv, b, hu, hv⟩
        have hb : b ≠ a := by
          rintro rfl
          by_cases h : u = x
          · subst h
            exact hne (by rw [hp.place_eq hx' hy' hv hxy huv])
          · obtain rfl := hp.place_eq hx' hy' hu hxy (Ne.symm h)
            exact hne (by rw [hp.place_eq hy' hx' hv hxy.symm huv, Sym2.eq_swap])
        exact ⟨huv, b, ⟨hu, hb⟩, hv, hb⟩
      · rintro ⟨huv, b, ⟨hu, hb⟩, hv, -⟩
        refine ⟨fun h => hb ?_, huv, b, hu, hv⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hp.letter_eq hu hx', hp.letter_eq hu hy']
  rw [StrandChordDeletion.deleteChord, chords_ofWords hw, h1, ofRaw_joined_marks hL fun b => ?_]
  · simp only [hs]
  · rw [← hw b]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hs]
    exact List.filter_sublist.count_le b

end Words

variable {m d : ℕ} {W : Fin m → List (Fin d × Bool)}

/-- A foot lies on the strand of its place. -/
theorem mem_iff_of_foot (hW : IsFeetCode W) {f : Fin d × Bool} {x : Fin m × ℕ}
    (hx : (W x.1)[x.2]? = some f) {i : Fin m} : f ∈ W i ↔ x.1 = i := by
  refine ⟨fun h => by_contra fun hne => hW.2.1 _ _ hne (List.mem_of_getElem? hx) h, ?_⟩
  rintro rfl
  exact List.mem_of_getElem? hx

/-- Every foot has one place. -/
theorem existsUnique_foot (hW : IsFeetCode W) (f : Fin d × Bool) :
    ∃! x : Fin m × ℕ, (W x.1)[x.2]? = some f := by
  obtain ⟨i, hi⟩ := hW.2.2 f
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
  refine ⟨(i, k), hk, fun ⟨i', k'⟩ hx => ?_⟩
  obtain rfl := (mem_iff_of_foot hW hx).1 hi
  exact Prod.ext rfl ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hx).1 (hW.1 _)).1
    (hx.trans hk.symm))

/-- The number of every chord occurs twice along the strands. -/
theorem sum_count_feet (hW : IsFeetCode W) (j : Fin d) :
    ∑ i, ((W i).map Prod.fst).count j = 2 := by
  have h1 (f : Fin d × Bool) : ∑ i, (W i).count f = 1 := by
    obtain ⟨x, hx, -⟩ := existsUnique_foot hW f
    rw [Finset.sum_eq_single x.1 (fun i _ hi => List.count_eq_zero.2 fun h => hi
      ((mem_iff_of_foot hW hx).1 h).symm) fun h => absurd (Finset.mem_univ _) h]
    exact List.count_eq_one_of_mem (hW.1 _) (List.mem_of_getElem? hx)
  have h2 (l : List (Fin d × Bool)) :
      (l.map Prod.fst).count j = l.count (j, false) + l.count (j, true) := by
    induction l with
    | nil => rfl
    | cons f l ih =>
      obtain ⟨i, b⟩ := f
      cases b <;> simp [List.count_cons, ih] <;> ring
  simp only [h2, Finset.sum_add_distrib, h1]

/-- **A chord joins two strands.**  Let the feet of the chord `j` be at the places `x` and `y`.
Then `j` joins the strands `a` and `b` in the proofs exactly if the chord `{x, y}` does so
officially. -/
theorem joinsStrands_iff (hW : IsFeetCode W) {j : Fin d} {x y : Fin m × ℕ}
    (hx : (W x.1)[x.2]? = some (j, false)) (hy : (W y.1)[y.2]? = some (j, true)) (a b : Fin m) :
    JoinsStrands W a b j ↔ StrandChordDeletion.JoinsStrands s(x, y) a b := by
  rw [JoinsStrands, mem_iff_of_foot hW hx, mem_iff_of_foot hW hx, mem_iff_of_foot hW hy,
    mem_iff_of_foot hW hy]
  exact Sym2.eq_iff.symm

/-- **The deletion of a chord.**  Let the feet of the chord `j` be at the places `x` and `y`.  The
official diagram of the feet that the proofs keep when they erase the chord `j` is the official
diagram of all the feet without the chord `{x, y}`. -/
theorem deleteChord_ofWords_feet {W : Fin m → List (Fin (d + 1) × Bool)} (hW : IsFeetCode W)
    {j : Fin (d + 1)} {x y : Fin m × ℕ} (hx : (W x.1)[x.2]? = some (j, false))
    (hy : (W y.1)[y.2]? = some (j, true)) :
    ofWords (fun i => (eraseChord W j i).map Prod.fst) =
      StrandChordDeletion.deleteChord (ofWords fun i => (W i).map Prod.fst) s(x, y) := by
  have hxy : x ≠ y := by
    rintro rfl
    simp [hx] at hy
  rw [deleteChord_ofWords (sum_count_feet hW) hxy (a := j) (by simp [hx]) (by simp [hy]),
    ← ofWords_map (Fin.succAbove_right_injective (p := j))]
  congr 1
  funext i
  rw [List.filter_map, List.map_map]
  have h := congrArg (List.map Prod.fst) (map_liftFoot_eraseChord W j i)
  rw [List.map_map] at h
  exact h

end Published2.Links.StrandWords
