/-
Each strand of the part of a diagram above a line has two ends on the line.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Words
import Canon.Lemmas.BorderedKnot.Multigraded.Names

/-!
# The ends of the strands above a line

The part of a knot diagram above a line that does not lie below its last row consists of arcs, so
each of its strands has exactly two ends on the line.

## Main results

* `ComparisonTheorems.Strands.strandAt_pairingBelow`: the pairing of the points of a line joins points on
  one strand.
* `ComparisonTheorems.Strands.existsUnique_strandAt_eq`: each strand has two ends.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot Diagram IteratedProduct StateSum Regions

variable {D : MarkedSlicedDiagram} {i j : ℕ}

/-- A row without the end `x` joins it to nothing. -/
theorem simpleThrough_of_le : ∀ (s : List Elementary) (x : Bool × ℕ), simpleEnds s x.1 ≤ x.2 →
    simpleThrough s x = x
  | [], _, _ => rfl
  | e :: s, x, h => by
    have h' : e.ends x.1 + simpleEnds s x.1 ≤ x.2 := by simpa [simpleEnds] using h
    rw [simpleThrough, if_neg (by omega),
      simpleThrough_of_le s (x.1, x.2 - e.ends x.1) (by dsimp only; omega)]
    exact Prod.ext rfl (Nat.sub_add_cancel (by omega))

/-- If a set of points contains both ends of each arc of the first rows or neither, it contains with
a point the others on its strand. -/
theorem mem_iff_of_strandAt_eq {Z : ℕ → ℕ → Prop} (hZ : ∀ j < i, RespectsRow D.word Z j)
    {s t : ℕ} (h : strandAt D i i s = strandAt D i i t) : Z i s ↔ Z i t := by
  refine Iff.of_eq (congrArg (Quot.lift (fun p : ℕ × ℕ => Z p.1 p.2) ?_) h)
  rintro p q ⟨j, hj, x, rfl, rfl⟩
  by_cases hx : simpleEnds (Sliced.layer D.word j) x.1 ≤ x.2
  · rw [simpleThrough_of_le _ _ hx]
  · exact propext (hZ j hj x.1 x.2 (not_le.1 hx))

/-- The number of points of a line. -/
theorem lineCount_eq_length (hj : j < D.word.length) :
    lineCount D.word j = (D.dir.getD j []).length :=
  (length_of_orientedRow (IsOrientation.orientedRow_layer D.oriented hj)).1.symm

/-- The pieces of a diagram, by the numbers of their rows. -/
theorem getElem?_pieces (hj : j + 1 < D.word.length) :
    D.pieces[j]? = some (pieceOfRow (Sliced.layer D.word j) (D.dir.getD (j + 1) [])) := by
  have hlen := length_eq_of_isOrientation D.oriented
  rw [MarkedSlicedDiagram.pieces, List.getElem?_map, (List.getElem?_zip_eq_some
    (z := (Sliced.layer D.word j, D.dir.getD (j + 1) []))).2 ⟨?_, ?_⟩]
  · rfl
  · rw [List.getElem?_dropLast, if_pos (by omega)]
    simp [Sliced.layer, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < D.word.length by omega)]
  · rw [List.getElem?_tail]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j + 1 < D.dir.length by omega)]

/-- **The pairing of the points of a line joins points on one strand.** -/
theorem strandAt_pairingBelow (hj : j ≤ i) (hjw : j < D.word.length) :
    ∀ t ∈ Finset.Icc 1 (D.dir.getD j []).length,
      strandAt D i j (pairingBelow (D.pieces.take j) id t) = strandAt D i j t := by
  induction j with
  | zero => exact fun t _ => rfl
  | succ j ih =>
    obtain ⟨hfree, -⟩ := D.isCircleFree_take hjw
    obtain ⟨-, hp⟩ := D.isCircleFree_take (show j < D.word.length by omega)
    specialize ih (by omega) (by omega)
    rw [List.take_add_one, getElem?_pieces hjw, Option.toList_some] at hfree ⊢
    rw [isCircleFree_append] at hfree
    replace hfree := hfree.2.1
    rw [pairingBelow_append]
    obtain ⟨q, r, h1, h2, h3, h4⟩ := exists_layer_eq (D := D) (show j < D.word.length by omega)
    have hf := fun t ht => (hp t ht).1
    have hff := fun t ht => (hp t ht).2.1
    have hne := fun t ht => (hp t ht).2.2.1
    rw [lineCount_eq_length (by omega)] at hf hff hne
    have hc := fun h s hs => strandAt_crossing (D := D) (i := i) (j := j) (t := s) (by omega)
      (by omega) h hs
    have hM := fun h => strandAt_maximum (D := D) (i := i) (j := j) (by omega) (by omega) h
    have hm := fun h => strandAt_minimum (D := D) (i := i) (j := j) (by omega) (by omega) h
    generalize pairingBelow (D.pieces.take j) id = f at ih hf hff hne hfree
    simp only [pairingBelow_cons, pairingBelow_nil, pieceOfRow] at hfree ⊢
    generalize pieceIndex (Sliced.layer D.word j) = c at h1 h2 hc hM hm hfree
    subst h2
    generalize (D.dir.getD j []).length = m at *
    generalize (D.dir.getD (j + 1) []).length = m' at *
    have hcross : q + 2 + r = m → q + 2 + r = m' →
        (pieceKind (Sliced.layer D.word j) = .crossPos ∨
          pieceKind (Sliced.layer D.word j) = .crossNeg) → ∀ t ∈ Finset.Icc 1 m',
        strandAt D i (j + 1) (crossingPairing (q + 1) f t) = strandAt D i (j + 1) t := by
      rintro rfl rfl hk t ht
      have hs : Equiv.swap (q + 1) (q + 1 + 1) t ∈ Finset.Icc 1 (q + 2 + r) :=
        swap_mem_Icc (by omega) (by omega) ht
      rw [crossingPairing, ← hc hk _ (hf _ hs), ih _ hs, hc hk _ hs, Equiv.swap_apply_self]
    cases hk : pieceKind (Sliced.layer D.word j) <;> rw [hk] at h1 h3 h4 <;>
      simp only [Piece.pairingBelow, Elementary.ends] at h3 h4 ⊢
    case id =>
      have := D.closed.2 _ (List.getElem_mem (show j < D.word.length by omega))
      rw [show D.word[j] = Sliced.layer D.word j by
        rw [Sliced.layer, List.getD_eq_getElem _ _ (by omega)], h1] at this
      simp [List.countP_replicate] at this
    case crossPos => exact hcross (by omega) (by omega) (.inl hk)
    case crossNeg => exact hcross (by omega) (by omega) (.inr hk)
    case max =>
      obtain rfl : m' = m + 2 := by omega
      obtain ⟨hM1, hM2⟩ := hM hk
      intro t ht
      obtain rfl | h1 := eq_or_ne t (q + 1)
      · simp [maximumPairing, hM1]
      obtain rfl | h2 := eq_or_ne t (q + 1 + 1)
      · simp [maximumPairing, hM1]
      have hs := dropEnds_mem_Icc (by omega) (by omega) ht h1 h2
      rw [maximumPairing, if_neg h1, if_neg h2, ← hM2 _ (hf _ hs), ih _ hs, hM2 _ hs,
        shiftUp_dropEnds h1 h2]
    case min =>
      obtain rfl : m = m' + 2 := by omega
      obtain ⟨hm1, hm2⟩ := hm hk
      have hc1 : q + 1 ∈ Finset.Icc 1 (m' + 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hc2 : q + 1 + 1 ∈ Finset.Icc 1 (m' + 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      intro t ht
      have hs : shiftUp (q + 1) t ∈ Finset.Icc 1 (m' + 2) := shiftUp_mem_Icc ht
      have key : ∀ u ∈ Finset.Icc 1 (m' + 2), u ≠ q + 1 → u ≠ q + 1 + 1 →
          strandAt D i (j + 1) (dropEnds (q + 1) u) = strandAt D i j u := fun u hu h1 h2 => by
        rw [hm2 _ (dropEnds_mem_Icc (by omega) (by omega) hu h1 h2), shiftUp_dropEnds h1 h2]
      have hfree := hfree hk
      rw [minimumPairing, hm2 t ht]
      split_ifs with h1 h2
      · rw [key _ (hf _ hc2) (fun h => hfree ((congrArg f h).symm.trans (hff _ hc2))) (hne _ hc2),
          ih _ hc2, ← hm1, ← ih _ hs, h1]
      · rw [key _ (hf _ hc1) (hne _ hc1) hfree, ih _ hc1, hm1, ← ih _ hs, h2]
      · rw [key _ (hf _ hs) h1 h2, ih _ hs]

/-- **Each strand above a line has two ends on it**: every point of the line lies on one strand with
exactly one other point of the line. -/
theorem existsUnique_strandAt_eq (hi : i < D.word.length) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 (D.dir.getD i []).length) :
    ∃! s, s ∈ Finset.Icc 1 (D.dir.getD i []).length ∧ s ≠ t ∧
      strandAt D i i s = strandAt D i i t := by
  have hp := (D.isCircleFree_take hi).2
  have h := strandAt_pairingBelow le_rfl hi t ht
  rw [← lineCount_eq_length hi] at ht ⊢
  obtain ⟨h1, -, h3, Z, hZ, -, hZ'⟩ := hp t ht
  refine ⟨_, ⟨h1, h3, h⟩, fun s ⟨hs, hne, h⟩ => ?_⟩
  exact ((hZ' s hs).1 ((mem_iff_of_strandAt_eq hZ h).2 ((hZ' t ht).2 (.inl rfl)))).resolve_left hne

end ComparisonTheorems.Strands
