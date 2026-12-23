/-
Seams on the two sides of an open cut.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SlidePieces
import Canon.Lemmas.FoamCategories.SpaceFoam.Crossings

/-!
# Seams on the two sides of an open cut

What happens on one side of an open cut does not see the sheets on the other side, and a seam on one
side slides past everything on the other.

* `FoamCat.SpaceFoam.sheeted_crossingCell_left`, `FoamCat.SpaceFoam.sheeted_crossingCell_right`:
  crossings with further sheets beside them.
* `FoamCat.SpaceFoam.slideLeftVertex_seamWord`, `FoamCat.SpaceFoam.slideRightVertex_seamWord`: the
  slide of a seam past one other seam is their crossing.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat

variable (k : Type u) [CommRing k] (L' R' L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The crossing `crossingUp` between further sheets. -/
theorem sheeted_crossingUp :
    sheeted k (eraseZeros L') (eraseZeros R') (crossingUp k L a b c R) =
      crossingUp k (L' ++ L) a b c (R ++ R') := by
  simp only [crossingUp, placed, map_mul, sheeted_whisk, sheeted_pieceCell', List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.map_nil, List.append_assoc, List.cons_append]

/-- The crossing `crossingDown` between further sheets. -/
theorem sheeted_crossingDown :
    sheeted k (eraseZeros L') (eraseZeros R') (crossingDown k L a b c R) =
      crossingDown k (L' ++ L) a b c (R ++ R') := by
  simp only [crossingDown, placed, map_mul, sheeted_whisk, sheeted_pieceCell', List.map_append,
    map_shift_mergeWord, map_shift_splitWord, List.map_nil, List.append_assoc, List.cons_append]

namespace SpaceFoam

variable {k} {i j m n N c d e : ℕ} {S T U : Finset ℕ}

/-- Sheets to the left of an open cut stand beside everything on its right. -/
theorem left_of_open (him : i ≤ m) (hm : m ∈ S) (hc : m < c) :
    beforeCut i S c = facets S i m ++ beforeCut m S c ∧ leftOfCut i S c = leftOfCut m S c := by
  obtain ⟨L, a, h⟩ := exists_facets_eq_append (S := S) hc
  simp [beforeCut, leftOfCut, facets_append him hc.le hm, h]

/-- Sheets to the right of an open cut stand beside everything on its left. -/
theorem right_of_open (hmj : m ≤ j) (hm : m ∈ S) (hc : c < m) :
    afterCut j S c = afterCut m S c ++ facets S m j ∧ rightOfCut j S c = rightOfCut m S c := by
  obtain ⟨b, R, h⟩ := exists_facets_eq_cons (S := S) hc
  simp [afterCut, rightOfCut, facets_append hc.le hmj hm, h]

/-- Facets have no zeros to erase. -/
theorem eraseZeros_facets : eraseZeros (facets S i j) = facets S i j :=
  eraseZeros_eq_self zero_notMem_facets

/-- A crossing with further sheets on its left. -/
theorem sheeted_crossingCell_left (him : i ≤ m) (hm : m ∈ S) (hc : m < c) (hd : m < d) :
    sheeted k (facets S i m) [] (crossingCell k m j S c d) = crossingCell k i j S c d := by
  obtain ⟨h₁, h₂⟩ := left_of_open him hm hc
  obtain ⟨h₃, h₄⟩ := left_of_open him hm hd
  rw [← eraseZeros_facets (S := S) (i := i) (j := m), ← eraseZeros_nil]
  unfold crossingCell touchingCell touchingCellInv freeCell freeCellInv seamVertex
  split_ifs <;>
    simp only [sheeted_mergeAssoc, sheeted_mergeCoassoc, sheeted_squareToN, sheeted_squareToI,
      sheeted_crossingUp, sheeted_crossingDown, sheeted_pieceCell', List.append_nil, h₁, h₂, h₃, h₄]

/-- A crossing with further sheets on its right. -/
theorem sheeted_crossingCell_right (hmj : m ≤ j) (hm : m ∈ S) (hc : c < m) (hd : d < m) :
    sheeted k [] (facets S m j) (crossingCell k i m S c d) = crossingCell k i j S c d := by
  obtain ⟨h₁, h₂⟩ := right_of_open hmj hm hc
  obtain ⟨h₃, h₄⟩ := right_of_open hmj hm hd
  rw [← eraseZeros_facets (S := S) (i := m) (j := j), ← eraseZeros_nil]
  unfold crossingCell touchingCell touchingCellInv freeCell freeCellInv seamVertex
  split_ifs <;>
    simp only [sheeted_mergeAssoc, sheeted_mergeCoassoc, sheeted_squareToN, sheeted_squareToI,
      sheeted_crossingUp, sheeted_crossingDown, sheeted_pieceCell', List.nil_append, h₁, h₂, h₃, h₄]

/-- A seam with further sheets on its left. -/
theorem map_shift_seamWord (him : i ≤ m) (hm : m ∈ S) (hc : m < c) :
    (seamWord m j S c).map (WebStep.shift (facets S i m).length) = seamWord i j S c := by
  obtain ⟨h₁, h₂⟩ := left_of_open him hm hc
  rw [← eraseZeros_facets (S := S) (i := i) (j := m)]
  unfold seamWord seamVertex
  split_ifs <;> simp only [Vertex.word, map_shift_mergeWord, map_shift_splitWord, h₁, h₂]

/-- A seam with further sheets on its right. -/
theorem seamWord_right (hmj : m ≤ j) (hm : m ∈ S) (hc : c < m) :
    seamWord i m S c = seamWord i j S c := by
  unfold seamWord seamVertex
  rw [(right_of_open hmj hm hc).2]

/-- The facets between two cuts on the two sides of an open one. -/
theorem facets_between (hc : c < m) (hd : m < d) (hm : m ∈ S) :
    (facets S c d).tail.dropLast = afterCut m S c ++ beforeCut m S d := by
  rw [facets_append hc.le hd.le hm, facets_right_cut hc, facets_left_cut hd]
  simp

/-- A seam slides past a single seam on the right of an open cut: this is their crossing. -/
theorem slideLeftVertex_seamWord (him : i ≤ m) (hmj : m ≤ j) (hm : m ∈ S) (he : i < e ∧ e < m)
    (hd : m < d ∧ d < j) :
    slideLeftVertex k n (beforeCut i S e) (seamVertex i m S e) (afterCut m S e) []
      (seamWord m j S d) (facets S m j) = crossingCell k i j S e d := by
  have ht : ¬ Touch S e d := fun h => h m hm ⟨he.2, hd.1⟩
  have hv : seamVertex i m S e = seamVertex i j S e := by
    simp only [seamVertex, (right_of_open hmj hm he.2).2]
  have hw : seamVertex m j S d = seamVertex i j S d := by
    simp only [seamVertex, (left_of_open him hm hd.1).2]
  rw [seamWord_eq hd.1 hd.2, slideLeftVertex_cons (rest := []) (A := beforeCut m S d)
    (B := afterCut j S d) _ _ _ _ _ (by rw [wordAct_nil, facets_eq_input hd.1 hd.2])]
  have hl : 0 ∉ (FoamPiece.interchange (seamVertex i j S e) (afterCut m S e ++ beforeCut m S d)
      (seamVertex i j S d)).labels := by
    simp only [FoamPiece.labels, List.mem_append, not_or]
    exact ⟨zero_notMem_labels he.1 (by omega), zero_notMem_labels (by omega) hd.2⟩
  rw [crossingCell, if_pos (by omega), if_neg ht, freeCell, facets_between he.2 hd.1 hm, pieceCell,
    if_neg hl, eraseZeros_eq_self (zero_notMem_beforeCut he.1),
    eraseZeros_eq_self (zero_notMem_afterCut hd.2)]
  simp [slideLeftVertex, hv, hw]

/-- A seam slides past a single seam on the left of an open cut: this is their crossing. -/
theorem slideRightVertex_seamWord (him : i ≤ m) (hmj : m ≤ j) (hm : m ∈ S)
    (he : m < e ∧ e < j) (hd : i < d ∧ d < m) :
    slideRightVertex k n [] (beforeCut m S e) (seamVertex m j S e) (afterCut j S e)
      (seamWord i m S d) (facets S i m) = crossingCell k i j S e d := by
  have ht : ¬ Touch S d e := fun h => h m hm ⟨hd.2, he.1⟩
  have hv : seamVertex m j S e = seamVertex i j S e := by
    simp only [seamVertex, (left_of_open him hm he.1).2]
  have hw : seamVertex i m S d = seamVertex i j S d := by
    simp only [seamVertex, (right_of_open hmj hm hd.2).2]
  rw [seamWord_eq hd.1 hd.2, slideRightVertex_cons (rest := []) (A := beforeCut i S d)
    (B := afterCut m S d) _ _ _ _ _ (by rw [wordAct_nil, facets_eq_input hd.1 hd.2])]
  have hl : 0 ∉ (FoamPiece.interchangeInv (seamVertex i j S d) (afterCut m S d ++ beforeCut m S e)
      (seamVertex i j S e)).labels := by
    simp only [FoamPiece.labels, List.mem_append, not_or]
    exact ⟨zero_notMem_labels hd.1 (by omega), zero_notMem_labels (by omega) he.2⟩
  rw [crossingCell, if_neg (by omega), if_neg ht, freeCellInv, facets_between hd.2 he.1 hm,
    pieceCell, if_neg hl, eraseZeros_eq_self (zero_notMem_beforeCut hd.1),
    eraseZeros_eq_self (zero_notMem_afterCut he.2)]
  simp [slideRightVertex, hv, hw]

/-- What is made of the sheets between two cuts depends on the cuts between them. -/
theorem between_congr (h : ∀ x, i < x → x < j → (x ∈ S ↔ x ∈ T)) (hc : i < c)
    (hc' : c < j) :
    beforeCut i S c = beforeCut i T c ∧ seamVertex i j S c = seamVertex i j T c ∧
      afterCut j S c = afterCut j T c := by
  have h₁ : facets S i c = facets T i c := facets_congr fun x hx hx' => h x hx (by omega)
  have h₂ : facets S c j = facets T c j := facets_congr fun x hx hx' => h x (by omega) hx'
  simp only [beforeCut, seamVertex, leftOfCut, rightOfCut, afterCut, h₁, h₂, h c hc hc', and_self]

/-- What is made of the sheets between two cuts depends on the cuts between them. -/
theorem crossingCell_congr (h : ∀ x, i < x → x < j → (x ∈ S ↔ x ∈ T)) (hcd : c ≠ d)
    (hc : i < c ∧ c < j) (hd : i < d ∧ d < j) :
    crossingCell k i j S c d = crossingCell k i j T c d := by
  have key : ∀ {p q}, i < p → p < q → q < j → facets S i p = facets T i p ∧
      facets S p j = facets T p j ∧ facets S i q = facets T i q ∧ facets S q j = facets T q j ∧
        facets S p q = facets T p q ∧ (Touch S p q ↔ Touch T p q) := fun hp hpq hq =>
    ⟨facets_congr fun x hx hx' => h x hx (by omega),
      facets_congr fun x hx hx' => h x (by omega) hx',
      facets_congr fun x hx hx' => h x hx (by omega),
      facets_congr fun x hx hx' => h x (by omega) hx',
      facets_congr fun x hx hx' => h x (by omega) (by omega),
      touch_congr fun x hx hx' => h x (by omega) (by omega)⟩
  have hcS := h c hc.1 hc.2
  have hdS := h d hd.1 hd.2
  rcases hcd.lt_or_gt with hlt | hlt
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := key hc.1 hlt hd.2
    simp only [crossingCell, hlt, if_true, touchingCell, freeCell, seamVertex, beforeCut, leftOfCut,
      rightOfCut, afterCut, h₁, h₂, h₃, h₄, h₅, h₆, hcS, hdS]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := key hd.1 hlt hc.2
    simp only [crossingCell, hlt.not_gt, if_false, touchingCellInv, freeCellInv, seamVertex,
      beforeCut, leftOfCut, rightOfCut, afterCut, h₁, h₂, h₃, h₄, h₅, h₆, hcS, hdS]

/-- The web of a seam depends on the cuts up to an open one. -/
theorem seamWord_congr_left (hS : m ∈ S) (hT : m ∈ T) (h : ∀ x, x < m → (x ∈ S ↔ x ∈ T))
    (hmN : m ≤ N) (hc : 0 < c) (hcm : c < m) : seamWord 0 N S c = seamWord 0 N T c := by
  rw [← seamWord_right hmN hS hcm, ← seamWord_right hmN hT hcm]
  obtain ⟨h₁, h₂, -⟩ := between_congr (i := 0) (j := m) (fun x _ hx => h x hx) hc hcm
  rw [seamWord, seamWord, h₁, h₂]

/-- The web of a seam on the right of an open cut, with the sheets on its left. -/
theorem map_shift_seamWord' (hU : m ∈ U) (hS : ∀ x, m < x → (x ∈ U ↔ x ∈ S))
    (hT : ∀ x, x < m → (x ∈ U ↔ x ∈ T)) (hc : m < c) (hcN : c < N) :
    (seamWord m N S c).map (WebStep.shift (facets T 0 m).length) = seamWord 0 N U c := by
  obtain ⟨h₁, h₂, -⟩ := between_congr (i := m) (j := N) (fun x hx _ => hS x hx) hc hcN
  rw [← map_shift_seamWord (Nat.zero_le m) hU hc, seamWord, seamWord, h₁, h₂,
    facets_congr fun x _ hx => hT x hx]

end SpaceFoam

end FoamCat
