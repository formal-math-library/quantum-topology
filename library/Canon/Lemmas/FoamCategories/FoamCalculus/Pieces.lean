/-
The webs between which the pieces of foams go.
-/
import Canon.FoamCategories.Foam.Generators
import Canon.Lemmas.FoamCategories.FoamCalculus.Words

/-!
# The webs between which the pieces of foams go

For labels at most `n`, with zeros allowed, every piece between identity sheets is a span of
diagrams between the smart words of its two webs.

* `FoamCat.pieceCell_cup_mem`, …, `FoamCat.pieceCell_coassoc_mem`: the pieces.
* `FoamCat.placed_mem`: a piece with words on its two sides.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The spans of foams between two webs out of an object. -/
abbrev foamCells (o : Option (List ℕ)) (x y : List WebStep) : Submodule k (FoamCell k) :=
  cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y

variable {k n}

/-- A piece whose two webs fit is a foam between them, placed between sheets. -/
theorem pieceCell_mem {π : FoamPiece} (h₀ : 0 ∉ π.labels) (hs : 0 ∉ π.source) {t : List ℕ}
    (hb : wordAct (webAct n) π.bottom (some π.source) = some t)
    (ht : wordAct (webAct n) π.top (some π.source) = some t) (L R : List ℕ) :
    pieceCell k L π R ∈ foamCells k n (some (eraseZeros (L ++ π.source ++ R)))
      (π.bottom.map (WebStep.shift (eraseZeros L).length))
      (π.top.map (WebStep.shift (eraseZeros L).length)) := by
  rw [pieceCell, if_neg h₀]
  refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
  · simp [FoamGen.reg, eraseZeros_eq_self hs]
  · simp only [FoamGen.reg, FoamGen.dom, FoamGen.cod]
    rw [wordAct_map_shift hb, wordAct_map_shift ht]
  · simp [FoamGen.dom]
  · simp [FoamGen.cod, isDiag_nil_iff]

/-- A dot is a foam from the empty web to itself. -/
theorem pieceCell_dot_mem (L : List ℕ) (a : ℕ) (j : Fin a) (R : List ℕ) :
    pieceCell k L (.dot a j) R ∈ foamCells k n (some (eraseZeros (L ++ [a] ++ R))) [] [] := by
  have ha : a ≠ 0 := by have := j.isLt; omega
  exact pieceCell_mem (π := .dot a j) (t := [a]) (by simpa [FoamPiece.labels] using ha.symm)
    (by simpa [FoamPiece.source] using ha.symm) rfl rfl L R

section Pieces

variable (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The word of a merge, moved to a position. -/
theorem mergeWord_eq (ha : a ≠ 0) (hb : b ≠ 0) :
    mergeWord L a b = [WebStep.merge 0].map (WebStep.shift (eraseZeros L).length) := by
  simp [mergeWord, ha, hb, WebStep.shift]

/-- The word of a split, moved to a position. -/
theorem splitWord_eq (ha : a ≠ 0) (hb : b ≠ 0) :
    splitWord L a b = [WebStep.split 0 a].map (WebStep.shift (eraseZeros L).length) := by
  simp [splitWord, ha, hb, WebStep.shift]

/-- A merge word with an erased edge is empty. -/
theorem mergeWord_eq_nil (h : a = 0 ∨ b = 0) : mergeWord L a b = [] :=
  if_pos h

/-- A split word with an erased edge is empty. -/
theorem splitWord_eq_nil (h : a = 0 ∨ b = 0) : splitWord L a b = [] :=
  if_pos h

/-- A piece with an erased edge is an identity foam. -/
theorem pieceCell_eq_one {π : FoamPiece} (h : 0 ∈ π.labels) : pieceCell k L π R = 1 :=
  if_pos h

/-- A cup goes from the empty web to the digon. -/
theorem pieceCell_cup_mem (h : a + b ≤ n) :
    pieceCell k L (.cup a b) R ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) []
      (mergeWord L a b ++ splitWord L a b) := by
  by_cases h₀ : a = 0 ∨ b = 0
  · rw [pieceCell_eq_one L R (π := .cup a b) (by simpa [FoamPiece.labels, eq_comm] using h₀),
      mergeWord_eq_nil L a b h₀, splitWord_eq_nil L a b h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    rw [mergeWord_eq L a b ha hb, splitWord_eq L a b ha hb, ← List.map_append]
    exact pieceCell_mem (π := .cup a b) (t := [a + b]) (by simp [FoamPiece.labels]; omega)
      (by simp [FoamPiece.source]; omega) rfl
      (by simp [FoamPiece.top, FoamPiece.source, webAct, WebStep.apply, WebStep.mergeLabels,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, h]) L R

/-- A cap goes from the digon to the empty web. -/
theorem pieceCell_cap_mem (h : a + b ≤ n) :
    pieceCell k L (.cap a b) R ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R)))
      (mergeWord L a b ++ splitWord L a b) [] := by
  by_cases h₀ : a = 0 ∨ b = 0
  · rw [pieceCell_eq_one L R (π := .cap a b) (by simpa [FoamPiece.labels, eq_comm] using h₀),
      mergeWord_eq_nil L a b h₀, splitWord_eq_nil L a b h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    rw [mergeWord_eq L a b ha hb, splitWord_eq L a b ha hb, ← List.map_append]
    exact pieceCell_mem (π := .cap a b) (t := [a + b]) (by simp [FoamPiece.labels]; omega)
      (by simp [FoamPiece.source]; omega)
      (by simp [FoamPiece.bottom, FoamPiece.source, webAct, WebStep.apply, WebStep.mergeLabels,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, h]) rfl L R

/-- A zip goes from two parallel edges to their merge and split. -/
theorem pieceCell_zip_mem (h : a + b ≤ n) :
    pieceCell k L (.zip a b) R ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) []
      (splitWord L a b ++ mergeWord L a b) := by
  by_cases h₀ : a = 0 ∨ b = 0
  · rw [pieceCell_eq_one L R (π := .zip a b) (by simpa [FoamPiece.labels, eq_comm] using h₀),
      mergeWord_eq_nil L a b h₀, splitWord_eq_nil L a b h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    rw [mergeWord_eq L a b ha hb, splitWord_eq L a b ha hb, ← List.map_append]
    exact pieceCell_mem (π := .zip a b) (t := [a, b]) (by simp [FoamPiece.labels]; omega)
      (by simp [FoamPiece.source]; omega) rfl
      (by simp [FoamPiece.top, FoamPiece.source, webAct, WebStep.apply, WebStep.mergeLabels,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, h]) L R

/-- An unzip goes from the merge and split to two parallel edges. -/
theorem pieceCell_unzip_mem (h : a + b ≤ n) :
    pieceCell k L (.unzip a b) R ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R)))
      (splitWord L a b ++ mergeWord L a b) [] := by
  by_cases h₀ : a = 0 ∨ b = 0
  · rw [pieceCell_eq_one L R (π := .unzip a b) (by simpa [FoamPiece.labels, eq_comm] using h₀),
      mergeWord_eq_nil L a b h₀, splitWord_eq_nil L a b h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    rw [mergeWord_eq L a b ha hb, splitWord_eq L a b ha hb, ← List.map_append]
    exact pieceCell_mem (π := .unzip a b) (t := [a, b]) (by simp [FoamPiece.labels]; omega)
      (by simp [FoamPiece.source]; omega)
      (by simp [FoamPiece.bottom, FoamPiece.source, webAct, WebStep.apply, WebStep.mergeLabels,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, h]) rfl L R

/-- A seam crossing of splits with an erased edge joins equal webs. -/
theorem splitLeft_eq_splitRight (h : a = 0 ∨ b = 0 ∨ c = 0) :
    splitLeft L a b c = splitRight L a b c := by
  rcases h with rfl | rfl | rfl <;> simp [splitLeft, splitRight, splitWord]

/-- A seam crossing of splits goes from the left splits to the right splits. -/
theorem pieceCell_assoc_mem :
    pieceCell k L (.assoc a b c) R ∈ foamCells k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
      (splitLeft L a b c) (splitRight L a b c) := by
  by_cases h₀ : a = 0 ∨ b = 0 ∨ c = 0
  · rw [pieceCell_eq_one L R (π := .assoc a b c) (by simpa [FoamPiece.labels, eq_comm] using h₀),
      splitLeft_eq_splitRight L a b c h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb, hc⟩ : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by omega
    have key := pieceCell_mem (k := k) (n := n) (π := .assoc a b c) (t := [a, b, c])
      (by simp [FoamPiece.labels]; omega) (by simp [FoamPiece.source]; omega)
      (by simp [FoamPiece.bottom, FoamPiece.source, webAct, WebStep.apply, WebStep.splitLabels,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc])
      (by simp [FoamPiece.top, FoamPiece.source, webAct, WebStep.apply, WebStep.splitLabels,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc, add_assoc]) L R
    simpa [FoamPiece.bottom, FoamPiece.top, FoamPiece.source, splitLeft, splitRight, splitWord,
      WebStep.shift, ha, hb, hc, eraseZeros_cons] using key

/-- A reverse seam crossing of splits goes from the right splits to the left splits. -/
theorem pieceCell_coassoc_mem :
    pieceCell k L (.coassoc a b c) R ∈ foamCells k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
      (splitRight L a b c) (splitLeft L a b c) := by
  by_cases h₀ : a = 0 ∨ b = 0 ∨ c = 0
  · rw [pieceCell_eq_one L R (π := .coassoc a b c)
        (by simpa [FoamPiece.labels, eq_comm] using h₀), splitLeft_eq_splitRight L a b c h₀]
    exact one_mem_cells _ _
  · obtain ⟨ha, hb, hc⟩ : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by omega
    have key := pieceCell_mem (k := k) (n := n) (π := .coassoc a b c) (t := [a, b, c])
      (by simp [FoamPiece.labels]; omega) (by simp [FoamPiece.source]; omega)
      (by simp [FoamPiece.bottom, FoamPiece.source, webAct, WebStep.apply, WebStep.splitLabels,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc, add_assoc])
      (by simp [FoamPiece.top, FoamPiece.source, webAct, WebStep.apply, WebStep.splitLabels,
        Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc]) L R
    simpa [FoamPiece.bottom, FoamPiece.top, FoamPiece.source, splitLeft, splitRight, splitWord,
      WebStep.shift, ha, hb, hc, eraseZeros_cons] using key

end Pieces

/-- Words written on the two sides of a foam. -/
theorem whisk_mem {o o' : Option (List ℕ)} {x y X Y : List WebStep} {m : FoamCell k}
    (u v : List WebStep) (hm : m ∈ foamCells k n o' x y) (ho : wordAct (webAct n) v o = o')
    (hX : u ++ x ++ v = X) (hY : u ++ y ++ v = Y) :
    whisk k u v m ∈ foamCells k n o X Y :=
  Hom₂.whisk_mem_cells_of_eq u v ho hX hY hm

/-- A piece placed in a web. -/
theorem placed_mem {o o' : Option (List ℕ)} {L R : List ℕ} {π : FoamPiece}
    {x y X Y : List WebStep} (u v : List WebStep)
    (hm : pieceCell k L π R ∈ foamCells k n o' x y) (ho : wordAct (webAct n) v o = o')
    (hX : u ++ x ++ v = X) (hY : u ++ y ++ v = Y) :
    placed k u L π R v ∈ foamCells k n o X Y :=
  whisk_mem u v hm ho hX hY

end FoamCat
