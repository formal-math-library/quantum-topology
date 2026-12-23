import Canon.Lemmas.Graph.Transfer.Code
import Canon.Lemmas.Graph.Transfer.NetworkWord

/-!
# The letters of a word moved along the row

A word written as numbers on a cell of `k` sites and moved along the row by `s` sites
(`Graph.Transfer.place`) stands, on a row of `m` sites, for the image of its letters on the cell
under the map `i ↦ s + i` of the cell into the row (`Graph.Transfer.Letter.map`). This is what
lets the action of a cell word on the row be read from its action on the cell.

* `Graph.Transfer.RawLetter.toLetter_add`, `Graph.Transfer.map_toLetter_place`: one letter, and
  a word.
* `Graph.Transfer.map_toLetter_place_cellSite`: the word of a cell of `k` bits moved to the bit
  `b` of a row of `B` bits, with the map `Graph.Transfer.cellSite` of the cell into the row.
* `Graph.Transfer.ActsOnCode.place`: a cell word that acts on the code of the cell as a matrix
  acts, moved to the bit `b`, on the code of the row as the matrix placed on the bits of the
  cell.
-/

namespace Graph.Transfer

/-- The letter of a moved letter written as numbers is the image of its letter on a cell of `k`
sites under the map of the cell into the row. -/
theorem RawLetter.toLetter_add {k m r : ℕ} [NeZero k] [NeZero m] [NeZero r] (s : ℕ)
    {l : RawLetter} (hl : l.2.1 < k ∧ (l.1 = false → l.2.1 + 1 < k)) :
    RawLetter.toLetter m r (l.1, l.2.1 + s, l.2.2) =
      (RawLetter.toLetter k r l).map fun i : Fin k => Fin.ofNat m (s + i) := by
  obtain ⟨b, p, c⟩ := l
  cases b
  · have h2 : p + 1 < k := hl.2 rfl
    simp only [RawLetter.toLetter, Bool.false_eq_true, if_false, Letter.map, Fin.val_ofNat,
      Nat.mod_eq_of_lt hl.1, Nat.mod_eq_of_lt h2]
    congr 2 <;> omega
  · simp only [RawLetter.toLetter, if_true, Letter.map, Fin.val_ofNat, Nat.mod_eq_of_lt hl.1]
    congr 2; omega

/-- The letters of a word moved along the row are the images of its letters on a cell of `k`
sites under the map of the cell into the row. -/
theorem map_toLetter_place {k m r : ℕ} [NeZero k] [NeZero m] [NeZero r] (s : ℕ)
    {w : List RawLetter} (hw : ∀ l ∈ w, l.2.1 < k ∧ (l.1 = false → l.2.1 + 1 < k)) :
    (place s w).map (RawLetter.toLetter m r) =
      (w.map (RawLetter.toLetter k r)).map (Letter.map fun i : Fin k => Fin.ofNat m (s + i)) := by
  rw [place, List.map_map, List.map_map]
  exact List.map_congr_left fun l hl => RawLetter.toLetter_add s (hw l hl)

/-- The letters of a word of the cell of `k` bits moved to the bit `b` of a row of `B` bits
are the images of its letters on the cell under the map of the cell into the row. -/
theorem map_toLetter_place_cellSite {b k B r : ℕ} [NeZero r] (hb : b + k ≤ B)
    {w : List RawLetter} (hw : ∀ l ∈ w, l.2.1 < 2 * k) :
    (place (2 * b) w).map (RawLetter.toLetter (2 * B + 1) r) =
      (w.map (RawLetter.toLetter (2 * k + 1) r)).map (Letter.map (cellSite hb)) := by
  rw [map_toLetter_place (k := 2 * k + 1) (2 * b)
    fun l hl => ⟨Nat.lt_succ_of_lt (hw l hl), fun _ => Nat.succ_lt_succ (hw l hl)⟩]
  congr 2
  funext i
  refine Fin.ext ?_
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

/-- A word written as numbers whose letters that make a new vertex do so over a site other than
the first one never detaches the first site. -/
theorem ne_zero_of_mem_cuts_map_toLetter {m r : ℕ} [NeZero m] [NeZero r] {w : List RawLetter}
    (hw : ∀ l ∈ w, l.2.1 < m) (h0 : ∀ l ∈ w, l.1 = true → 1 ≤ l.2.1) :
    ∀ a ∈ w.map (RawLetter.toLetter m r), ∀ i ∈ a.cuts, i ≠ 0 := by
  intro a ha i hi
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  unfold RawLetter.toLetter at hi
  split_ifs at hi with h1
  · rw [Letter.cuts, List.mem_singleton] at hi
    intro hi0
    have h2 := congrArg Fin.val (hi.symm.trans hi0)
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hw l hl), Fin.val_zero] at h2
    have h3 := h0 l hl h1
    omega
  · simp [Letter.cuts] at hi

/-- **A cell word on the code of the row.** A word written as numbers on the cell of `k` bits,
with no new vertex over the first tooth of the cell, that acts on the code of the cell as the
matrix `m` acts, moved to the bit `b` of a row of `B` bits, on the code of the row as `m` placed
on the bits of the cell. -/
theorem ActsOnCode.place {K : Type*} [CommRing K] {b k B r : ℕ} [NeZero r] (c d : K)
    (wt : Fin r → K × K) (hb : b + k ≤ B) {w : List RawLetter} (hw : ∀ l ∈ w, l.2.1 < 2 * k)
    (h0 : ∀ l ∈ w, l.1 = true → 1 ≤ l.2.1) {m : Matrix (Fin k → Bool) (Fin k → Bool) K}
    (h : ActsOnCode (wordOp c d wt (w.map (RawLetter.toLetter (2 * k + 1) r))) m) :
    ActsOnCode
      (wordOp c d wt ((Graph.Transfer.place (2 * b) w).map (RawLetter.toLetter (2 * B + 1) r)))
      (placeCell hb m) := by
  rw [map_toLetter_place_cellSite hb hw]
  exact h.map_cellSite c d wt hb
    (ne_zero_of_mem_cuts_map_toLetter (fun l hl => Nat.lt_succ_of_lt (hw l hl)) h0)

end Graph.Transfer
