/-
The Gauss word of a word of chords between the edges of a closed curve.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordOrder
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The Gauss word of a word of chords

A word of chords between the edges of a closed curve has a Gauss word: the names of the chords in
the order in which the circle meets their feet, edge after edge.  It is a Gauss code of the chord
diagram of the word.

* `Kontsevich.Invariance.circleWord`: the Gauss word of a word of chords.
* `Kontsevich.Invariance.endpointWords_footCoord`: the Gauss code of the feet of a word, sorted
  by their places on the circle, is the Gauss word.
-/

open ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

/-- The chords of a word with a foot on the edge `e`, in the order in which the circle meets
their feet on `e`: from the top on a descending edge, from the bottom on an ascending edge. -/
def edgeChords (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) (e : Fin c) : List (Fin m) :=
  bif up e then ((List.finRange m).filter fun j => (w j).1 = e ∨ (w j).2 = e).reverse
  else (List.finRange m).filter fun j => (w j).1 = e ∨ (w j).2 = e

/-- The Gauss word of a word of chords: the chords in the order in which the circle meets their
feet, edge after edge. -/
def circleWord (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) : List (Fin m) :=
  (List.finRange c).flatMap (edgeChords up w)

/-- The chords with a foot on an edge. -/
theorem mem_edgeChords {up : Fin c → Bool} {w : Fin m → Fin c × Fin c} {a : Fin c}
    {j : Fin m} :
    j ∈ edgeChords up w a ↔ (w j).1 = a ∨ (w j).2 = a := by
  unfold edgeChords
  cases up a <;> simp

/-- The chords with a foot on an edge come in the order of the circle. -/
theorem pairwise_edgeChords (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) (a : Fin c) :
    (edgeChords up w a).Pairwise fun j j' => if up a then j' < j else j < j' := by
  unfold edgeChords
  cases h : up a
  · simpa using (List.pairwise_lt_finRange m).filter _
  · simpa using List.pairwise_reverse.mpr ((List.pairwise_lt_finRange m).filter _)

/-- The Gauss code of the artificial feet is the Gauss word of the word. -/
theorem endpointWords_footCoord (up : Fin c → Bool) (w : Fin m → Fin c × Fin c)
    (hw : ∀ j, (w j).1 ≠ (w j).2) :
    endpointWords
        (fun j b => ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1))) 0 =
      (circleWord up w).map Fin.val := by
  classical
  set e : Fin m → Bool → Fin 1 × ℝ :=
    fun j b => ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1)) with he
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  set F := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x => (e x.1 x.2).1 = 0 with hF
  set L : List (Fin m × Bool) := (List.finRange c).flatMap fun a =>
    (edgeChords up w a).map fun j => (j, decide ((w j).2 = a)) with hL
  -- the edge of a foot of `L`
  have hedge : ∀ a, ∀ j ∈ edgeChords up w a,
      (bif decide ((w j).2 = a) then (w j).2 else (w j).1) = a := by
    intro a j hj
    by_cases h2 : (w j).2 = a
    · simp [h2]
    · rcases mem_edgeChords.mp hj with h1 | h1
      · simp [h2, h1]
      · exact absurd h1 h2
  have hlt : ∀ (j j' : Fin m) (a a' : Fin c),
      (a < a' ∨ (a = a' ∧ if up a then j' < j else j < j')) →
      footCoord up m j a < footCoord up m j' a' := by
    intro j j' a a' h
    rw [← not_le, footCoord_le_footCoord_iff up j'.2 j.2]
    rintro (h' | ⟨h', h''⟩)
    · rcases h with h | ⟨h, -⟩
      · exact absurd h (not_lt.mpr h'.le)
      · exact absurd h h'.ne'
    · rcases h with h | ⟨-, h⟩
      · exact absurd h'.symm h.ne
      · subst h'
        split_ifs at h h'' <;> omega
  have hstrict : L.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2 := by
    rw [hL, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, (List.pairwise_lt_finRange c).imp ?_⟩
    · rw [List.pairwise_map]
      refine (pairwise_edgeChords up w a).imp_of_mem ?_
      intro j j' hj hj' hjj'
      show footCoord up m j _ < footCoord up m j' _
      rw [hedge a j hj, hedge a j' hj']
      exact hlt j j' a a (Or.inr ⟨rfl, hjj'⟩)
    · intro a a' haa' x hx y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hy
      show footCoord up m j _ < footCoord up m j' _
      rw [hedge a j hj, hedge a' j' hj']
      exact hlt j j' a a' (Or.inl haa')
  have hLnodup : L.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hstrict.imp fun h e' => absurd (e' ▸ h) (lt_irrefl _)
  have hmemL : ∀ x : Fin m × Bool, x ∈ L := by
    rintro ⟨j, b⟩
    rw [hL, List.mem_flatMap]
    refine ⟨bif b then (w j).2 else (w j).1, List.mem_finRange _,
      List.mem_map.mpr ⟨j, ?_, ?_⟩⟩
    · rw [mem_edgeChords]
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · cases b
      · have : ¬ (w j).2 = (w j).1 := fun h => hw j h.symm
        simp [this]
      · simp
  have hmemF : ∀ x : Fin m × Bool, x ∈ F := by
    intro x
    rw [hF, List.mem_filter]
    exact ⟨mem_allFeet x, by simp [he]⟩
  have hFnodup : F.Nodup := nodup_allFeet.filter _
  have hperm : (F.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).Perm L :=
    (List.perm_insertionSort _ F).trans
      ((List.perm_ext_iff_of_nodup hFnodup hLnodup).mpr
        fun x => ⟨fun _ => hmemL x, fun _ => hmemF x⟩)
  have hsort : F.insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) = L := by
    refine List.Perm.eq_of_pairwise (le := fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) ?_
      (List.pairwise_insertionSort _ F) (hstrict.imp le_of_lt) hperm
    intro a b _ _ h1 h2
    have := wordFeet_injective up w hw a.1 a.2 b.1 b.2 (Prod.ext rfl (le_antisymm h1 h2))
    exact Prod.ext this.1 this.2
  have hmap : L.map (fun x => (x.1 : ℕ)) = (circleWord up w).map Fin.val := by
    rw [hL, List.map_flatMap]
    unfold circleWord
    rw [List.map_flatMap]
    congr 1
    funext a
    rw [List.map_map]
    rfl
  show (F.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).map (fun x => (x.1 : ℕ)) = _
  rw [hsort, hmap]

end Invariance

end Kontsevich
