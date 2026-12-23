/-
The words of a configuration through the segments of a layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds
import Canon.Lemmas.FoamCategories.Kirby.Windows.Config

/-!
# Words through segments

In the block of a layer a configuration puts through every segment the word at the point where
the segment begins followed by the word at the point where it ends, or the half turn of this, as
the segment lies in the layer.  So the block sees only these composites and the multiplicities
outside it.

## Main definitions

* `FoamCat.orientWord`: a word along a segment as a word through it.
* `FoamCat.segmentForward`: whether a segment is read along its direction.
* `FoamCat.startMultiplicity`: the multiplicity outside the block where a segment begins.

## Main results

* `FoamCat.getElem?_bottomStrand`, `FoamCat.getElem?_topStrand`: the strands at the ends.
* `FoamCat.getElem?_layerThrough`: the words through the segments.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- A word from `n` parallels along a segment, as a word through it. -/
def orientWord (fwd : Bool) (n : ℕ) (w : List PlanarPiece) : ℕ × List PlanarPiece :=
  if fwd then (n, w) else (wordAfter n w, turnWord n w)

/-- Whether the word through a segment of the layer above the level `j` is read along it. -/
def segmentForward (j : ℕ) (σ : Segment r) : Bool :=
  if σ.tail.1 = σ.head.1 then
    if σ.tail.1 = j then decide (σ.tail.2 < σ.head.2) else decide (σ.head.2 < σ.tail.2)
  else decide (σ.tail.1 = j)

/-- The multiplicity outside a block, `A` below and `B` above, where a segment begins. -/
def startMultiplicity (j : ℕ) (A B : List ℕ) (σ : Segment r) : ℕ :=
  (if σ.tail.1 = j then A else B).getD σ.tail.2 0

theorem endPieces_eq_nil {slots : List ℕ} {L : List (ℕ × List PlanarPiece)} {t : ℕ}
    (h : ∀ i : ℕ, slots[i]? ≠ some t) : endPieces slots L t = [] := by
  simp only [endPieces, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨a, b⟩ hz hat
  simp only [beq_iff_eq] at hat
  subst hat
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.of_mem_zip hz).1
  exact h i hi

/-- The only end at a slot. -/
theorem endPieces_single {slots : List ℕ} {L : List (ℕ × List PlanarPiece)} {t i₀ : ℕ}
    {z : ℕ × List PlanarPiece} (hlen : slots.length = L.length)
    (h : ∀ i : ℕ, slots[i]? = some t ↔ i = i₀) (hz : L[i₀]? = some z) :
    endPieces slots L t = [z] := by
  have hi : i₀ < L.length := (List.getElem?_eq_some_iff.1 hz).1
  have hs := (h i₀).2 rfl
  have es : slots = slots.take i₀ ++ (t :: slots.drop (i₀ + 1)) := by
    conv_lhs => rw [← List.take_append_drop i₀ slots]
    rw [List.drop_eq_getElem?_toList_append, hs]
    rfl
  have eL : L = L.take i₀ ++ (z :: L.drop (i₀ + 1)) := by
    conv_lhs => rw [← List.take_append_drop i₀ L]
    rw [List.drop_eq_getElem?_toList_append, hz]
    rfl
  have h₁ : endPieces (slots.take i₀) (L.take i₀) t = [] := endPieces_eq_nil fun i hi' => by
    rw [List.getElem?_take] at hi'
    split at hi'
    · exact absurd ((h i).1 hi') (by omega)
    · simp at hi'
  have h₂ : endPieces (slots.drop (i₀ + 1)) (L.drop (i₀ + 1)) t = [] :=
    endPieces_eq_nil fun i hi' => by
      rw [List.getElem?_drop] at hi'
      exact absurd ((h _).1 hi') (by omega)
  rw [es, eL, endPieces_append (by simp [hlen]), h₁]
  simp only [endPieces] at h₂
  simp [endPieces, h₂]

/-- The two ends at a slot. -/
theorem endPieces_two {slots : List ℕ} {L : List (ℕ × List PlanarPiece)} {t i₀ i₁ : ℕ}
    {z z' : ℕ × List PlanarPiece} (hlen : slots.length = L.length) (hlt : i₀ < i₁)
    (h : ∀ i : ℕ, slots[i]? = some t ↔ i = i₀ ∨ i = i₁) (hz : L[i₀]? = some z)
    (hz' : L[i₁]? = some z') : endPieces slots L t = [z, z'] := by
  have h₁ : endPieces (slots.take i₁) (L.take i₁) t = [z] := by
    refine endPieces_single (i₀ := i₀) (by simp [hlen]) (fun i => ?_) (by simp [hlt, hz])
    rw [List.getElem?_take]
    split
    · rw [h i]; omega
    · simp; omega
  have h₂ : endPieces (slots.drop i₁) (L.drop i₁) t = [z'] := by
    refine endPieces_single (i₀ := 0) (by simp [hlen]) (fun i => ?_) (by simp [hz'])
    rw [List.getElem?_drop, h]
    omega
  conv_lhs => rw [← List.take_append_drop i₁ slots, ← List.take_append_drop i₁ L]
  rw [endPieces_append (by simp [hlen]), h₁, h₂]
  rfl

variable {l : TangleLayer r} {j t : ℕ} {σ : Segment r}

/-- The strand at an end of a segment below: it goes up exactly if the segment begins there. -/
theorem getElem?_bottomStrand (hσ : (layerSegments l j)[t]? = some σ) {P : ℕ}
    (hP : (bottomSlots l)[P]? = some t) :
    (l.dom TangleStrand.reverse PEmpty.elim)[P]? =
      some (σ.strand.1, decide (σ.tail = (j, P))) := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [layerSegments, Piece.dom, Piece.cod] at hσ
  all_goals simp only [bottomSlots, getElem?_straightSlots, getElem?_doubleSlots,
    getElem?_crossBottom] at hP
  all_goals
    rcases getElem?_three hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₁', h₂⟩
  all_goals simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁
  all_goals first
    | simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁'
    | skip
  all_goals simp only [List.getElem?_mapIdx, List.length_mapIdx, Option.map_eq_some_iff] at h₂
  all_goals first
    | (obtain ⟨z, hz, rfl⟩ := h₂)
    | (rcases (show t = pw.length ∨ t = pw.length + 1 by omega) with rfl | rfl <;>
        simp at h₂ <;> try subst h₂)
  all_goals simp only [Layer.dom, Piece.dom, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil]
  all_goals (first | (obtain ⟨c, up⟩ := z) | (obtain ⟨cx, ux⟩ := x))
  all_goals (first | (obtain ⟨cy, uy⟩ := y) | skip)
  all_goals (split_ifs at hP ⊢ <;> try omega)
  all_goals simp only [List.length_cons, List.length_nil] at *
  all_goals first
    | (refine Eq.trans ?_ (hz.trans ?_)
       · congr 1
         omega
       · cases up <;> simp [Segment.ofUpward, Segment.tail, Segment.strand]
         all_goals omega)
    | (rcases (show P = pw.length ∨ P = pw.length + 1 by omega) with rfl | rfl <;>
        cases ux <;> first
          | omega
          | (simp_all [Segment.ofUpward, Segment.tail, Segment.strand, TangleStrand.reverse]; done)
          | (cases uy <;> simp_all [Segment.ofUpward, Segment.tail, Segment.strand]))

/-- The strand at an end of a segment above: it goes up exactly if the segment ends there. -/
theorem getElem?_topStrand (hσ : (layerSegments l j)[t]? = some σ) {P : ℕ}
    (hP : (topSlots l)[P]? = some t) :
    (l.cod TangleStrand.reverse PEmpty.elim)[P]? =
      some (σ.strand.1, decide (σ.head = (j + 1, P))) := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [layerSegments, Piece.dom, Piece.cod] at hσ
  all_goals simp only [topSlots, getElem?_straightSlots, getElem?_doubleSlots,
    getElem?_crossTop] at hP
  all_goals
    rcases getElem?_three hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₁', h₂⟩
  all_goals simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁
  all_goals first
    | simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁'
    | skip
  all_goals simp only [List.getElem?_mapIdx, List.length_mapIdx, Option.map_eq_some_iff] at h₂
  all_goals first
    | (obtain ⟨z, hz, rfl⟩ := h₂)
    | (rcases (show t = pw.length ∨ t = pw.length + 1 by omega) with rfl | rfl <;>
        simp at h₂ <;> try subst h₂)
  all_goals simp only [Layer.cod, Piece.cod, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil]
  all_goals (first | (obtain ⟨c, up⟩ := z) | (obtain ⟨cx, ux⟩ := x))
  all_goals (first | (obtain ⟨cy, uy⟩ := y) | skip)
  all_goals (split_ifs at hP ⊢ <;> try omega)
  all_goals simp only [List.length_cons, List.length_nil] at *
  all_goals first
    | (refine Eq.trans ?_ (hz.trans ?_)
       · congr 1
         omega
       · cases up <;> simp [Segment.ofUpward, Segment.head, Segment.strand]
         all_goals omega)
    | (rcases (show P = pw.length ∨ P = pw.length + 1 by omega) with rfl | rfl <;>
        cases ux <;> first
          | omega
          | (simp_all [Segment.ofUpward, Segment.head, Segment.strand, TangleStrand.reverse]; done)
          | (cases uy <;> simp_all [Segment.ofUpward, Segment.head, Segment.strand]))

variable {A B : List ℕ} {μ : ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
  (hA : IsLevel (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) W j)
  (hC : IsLevel (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (j + 1))

include hA hC

/-- **The word through a segment**: the word where it begins followed by the word where it ends,
from the multiplicity outside the block where it begins to that where it ends. -/
theorem getElem?_layerThrough (hσ : (layerSegments l j)[t]? = some σ) :
    let A' := levelPieces (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) W j
    let C' := levelPieces (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (j + 1)
    let n := startMultiplicity j A B σ
    (layerThrough l A' C')[t]? =
        some (orientWord (segmentForward j σ) n (W σ.tail ++ W σ.head)) ∧
      Fits n (W σ.tail) ∧ wordAfter n (W σ.tail) = μ t ∧ Fits (μ t) (W σ.head) := by
  intro A' C' n
  have ht : t < segmentCount l :=
    segmentCount_eq l j ▸ (List.getElem?_eq_some_iff.1 hσ).1
  have hlA : (bottomSlots l).length = A'.length := by
    rw [hA.length_levelPieces]
    simpa using hA.2.1
  have hlC : (topSlots l).length = C'.length := by
    rw [hC.length_levelPieces]
    simpa using hC.1
  obtain ⟨hend, hne⟩ := isEnd_layerSegments hσ
  have hbot : ∀ P, (bottomSlots l)[P]? = some t → (σ.tail = (j, P) ∨ σ.head = (j, P)) ∧
      ∃ p, A[P]? = some p ∧ A'[P]? = some (p, if σ.tail = (j, P) then W (j, P)
          else turnWord (μ t) (W (j, P))) ∧
        IsPointWord (decide (σ.tail = (j, P))) p (μ t) (W (j, P)) := fun P hP => by
    refine ⟨(hend (j, P)).2 (Or.inl ⟨rfl, hP⟩), ?_⟩
    obtain ⟨x, p, q, hx, hp, hq, e, hw⟩ :=
      hA.getElem (List.getElem?_eq_some_iff.1 (getElem?_bottomStrand hσ hP)).1
    obtain rfl := Option.some_injective _ (hx.symm.trans (getElem?_bottomStrand hσ hP))
    obtain rfl : q = μ t := by
      rw [List.getElem?_map, hP, Option.map_some] at hq
      exact (Option.some_injective _ hq).symm
    exact ⟨p, hp, e.trans (by simp [pointPiece]), hw⟩
  have htop : ∀ P, (topSlots l)[P]? = some t →
      (σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) ∧
      ∃ q, B[P]? = some q ∧ C'[P]? = some (μ t, if σ.head = (j + 1, P) then W (j + 1, P)
          else turnWord q (W (j + 1, P))) ∧
        IsPointWord (decide (σ.head = (j + 1, P))) (μ t) q (W (j + 1, P)) := fun P hP => by
    refine ⟨(hend (j + 1, P)).2 (Or.inr ⟨rfl, hP⟩), ?_⟩
    obtain ⟨x, p, q, hx, hp, hq, e, hw⟩ :=
      hC.getElem (List.getElem?_eq_some_iff.1 (getElem?_topStrand hσ hP)).1
    obtain rfl := Option.some_injective _ (hx.symm.trans (getElem?_topStrand hσ hP))
    obtain rfl : p = μ t := by
      rw [List.getElem?_map, hP, Option.map_some] at hp
      exact (Option.some_injective _ hp).symm
    exact ⟨q, hq, e.trans (by simp [pointPiece]), hw⟩
  obtain ⟨c, ⟨jT, iT⟩, ⟨jH, iH⟩⟩ := σ
  have hget : (layerThrough l A' C')[t]? =
      some (joinEnds (endPieces (bottomSlots l) A' t) (endPieces (topSlots l) C' t)) := by
    simp [layerThrough, ht]
  rw [hget]
  have hT := (hend (jT, iT)).1 (Or.inl rfl)
  have hH := (hend (jH, iH)).1 (Or.inr rfl)
  simp only [Segment.tail, Segment.head] at hT hH hne hbot htop hend
  simp only [Prod.mk.injEq] at hbot htop
  simp only [ne_eq, Prod.mk.injEq] at hne
  have others : ∀ i : ℕ, ((bottomSlots l)[i]? = some t ↔ (jT = j ∧ iT = i) ∨ (jH = j ∧ iH = i)) ∧
      ((topSlots l)[i]? = some t ↔ (jT = j + 1 ∧ iT = i) ∨ (jH = j + 1 ∧ iH = i)) := fun i => by
    refine ⟨⟨fun h => (hbot i h).1, fun h => ?_⟩, fun h => (htop i h).1, fun h => ?_⟩
    · rcases (hend (j, i)).1 (by simpa using h) with ⟨-, h⟩ | ⟨e, -⟩
      exacts [h, by simp only at e; omega]
    · rcases (hend (j + 1, i)).1 (by simpa using h) with ⟨e, -⟩ | ⟨-, h⟩
      exacts [by simp only at e; omega, h]
  rcases hT with ⟨eT, hT⟩ | ⟨eT, hT⟩ <;> rcases hH with ⟨eH, hH⟩ | ⟨eH, hH⟩ <;>
    subst jT jH
  · obtain ⟨-, p, hp, ep, fp, fp', -⟩ := hbot iT hT
    obtain ⟨-, q, hq, eq', fq, fq', -⟩ := hbot iH hH
    have hn : iT ≠ iH := fun e => hne ⟨rfl, e⟩
    simp only [true_and, if_neg hn, if_true,
      decide_true, decide_eq_false hn, Bool.false_eq_true, if_false] at ep eq' fp fp' fq fq'
    have hstart : n = p := by simp [n, startMultiplicity, List.getD, hp]
    rw [hstart, endPieces_eq_nil (L := C') fun i h => by
      rcases (others i).2.1 h with ⟨e, -⟩ | ⟨e, -⟩ <;> omega]
    refine ⟨?_, fp, fp', fq⟩
    rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · rw [endPieces_two hlA hlt (fun i => (others i).1.trans (by omega)) ep eq']
      simp only [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head, if_pos,
        decide_eq_true hlt]
      conv_lhs => rw [← fq', turnWord_turnWord fq]
    · rw [endPieces_two hlA hlt (fun i => (others i).1.trans (by omega)) eq' ep]
      simp only [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head, if_pos,
        decide_eq_false (Nat.not_lt_of_gt hlt), Bool.false_eq_true, if_false, wordAfter_append,
        fp', fq', turnWord_append]
  · obtain ⟨-, p, hp, ep, fp, fp', -⟩ := hbot iT hT
    obtain ⟨-, q, hq, eq', fq, fq', -⟩ := htop iH hH
    simp only [and_self, if_true, decide_true] at ep eq' fp fp' fq
    have hstart : n = p := by simp [n, startMultiplicity, List.getD, hp]
    rw [hstart, endPieces_single hlA (fun i => (others i).1.trans (by omega)) ep,
      endPieces_single hlC (fun i => (others i).2.trans (by omega)) eq']
    exact ⟨by simp [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head], fp, fp',
      fq⟩
  · obtain ⟨-, p, hp, ep, fp, fp', -⟩ := hbot iH hH
    obtain ⟨-, q, hq, eq', fq, fq', -⟩ := htop iT hT
    simp only [show j + 1 ≠ j by omega,
      show j ≠ j + 1 by omega, false_and, if_false, decide_false, Bool.false_eq_true]
      at ep eq' fp fp' fq fq'
    have hstart : n = q := by simp [n, startMultiplicity, List.getD, hq]
    rw [hstart, endPieces_single hlA (fun i => (others i).1.trans (by omega)) ep,
      endPieces_single hlC (fun i => (others i).2.trans (by omega)) eq']
    exact ⟨by simp [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head,
      wordAfter_append, fq', fp', turnWord_append], fq, fq', fp⟩
  · obtain ⟨-, p, hp, ep, fp, fp', -⟩ := htop iT hT
    obtain ⟨-, q, hq, eq', fq, fq', -⟩ := htop iH hH
    have hn : iT ≠ iH := fun e => hne ⟨rfl, e⟩
    simp only [true_and, if_neg hn.symm, if_true,
      decide_true, decide_eq_false hn.symm, Bool.false_eq_true, if_false] at ep eq' fp fp' fq fq'
    have hstart : n = p := by simp [n, startMultiplicity, List.getD, hp]
    rw [hstart, endPieces_eq_nil (L := A') fun i h => by
      rcases (others i).1.1 h with ⟨e, -⟩ | ⟨e, -⟩ <;> omega]
    refine ⟨?_, fp, fp', fq⟩
    rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · rw [endPieces_two hlC hlt (fun i => (others i).2.trans (by omega)) ep eq']
      simp [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head,
        Nat.not_lt_of_gt hlt, wordAfter_append, fp', fq', turnWord_append]
    · rw [endPieces_two hlC hlt (fun i => (others i).2.trans (by omega)) eq' ep]
      simp only [joinEnds, orientWord, segmentForward, Segment.tail, Segment.head]
      have e₁ := turnWord_turnWord fp
      obtain ⟨-, e₂, -⟩ := fits_turnWord fp
      rw [fp'] at e₁ e₂
      simp [hlt, e₁, e₂]

end FoamCat
